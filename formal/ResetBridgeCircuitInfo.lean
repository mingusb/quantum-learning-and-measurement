import ResetBridgeLocalList

/-!
# Physical preset experiments on an arbitrary list of causal ports
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}

open QuantumLearning.CombFactor
variable {d : List Port} {c : E → Circuit d} {z : E → ℂ}


def data (c : E → Circuit d) (z : E → ℂ) := fun x => (c x).scaled (z x)

inductive Receiver (c : E → Circuit d) (z : E → ℂ) (m : ℕ) : Procedures E
  | fresh {ι : Type} [Fintype ι] (T : Tester d (history d)) {H : ι → Sq d ℂ}
      (hh : ∀ i, (H i).PosSemidef) (ht : (∑ i, H i) = 1) :
      Receiver c z m (Fin m → ι) (fun y x => ∏ i, observed T (H (y i)) (c x) (z x))
  | bit (a b : Arm d) {u : ℂ} (hu : u * conj u = 1) (hm : 0 < m)
      (ha : ∀ i, axes hm u i * conj (axes hm u i) = 1)
      (he : ∀ x, parallelAccept a b u hm (c x) (z x) = circuitAccept a b u m (c x) (z x)) :
      Receiver c z m Bool (binary (fun x => circuitAccept a b u m (c x) (z x)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Meter.receiver (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (hc : ∀ x, (c x).ValidAt (z x)) (hm : 0 < M)
    (hp : Meter (portSpace d) (data c z) M Ω P) :
    Receiver c z M Ω P := by
  cases hp with
  | @fresh ι _ G hg ht hb =>
    obtain ⟨T,H,hh,he,hw⟩ := regular_receiver ha ho hg ht hb
    have h : outcomes (Phase.Metrology.independent M G) (data c z) =
        (fun y x => ∏ i, observed T (H (y i)) (c x) (z x)) := by
      funext y x
      have hp : (data c z x).PosSemidef := ((c x).physical _ (hc x)).1
      simp only [outcomes,independent_weight hp hg,recordWeight,hw]
      rfl
    rw [h]
    exact .fresh T hh he
  | @phase Z u hz hu =>
    obtain ⟨a,b,he⟩ := arms_realized ha ho hz
    have h : probability M Z u (data c z) =
        (fun x => circuitAccept a b u M (c x) (z x)) :=
      funext fun x => (circuitAccept_eq he (hc x) M u).symm
    rw [h]
    exact .bit a b hu hm (axes_unit hm hu) (fun x => protocols_equal a b u hm (hc x))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Run.receiver (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (hc : ∀ x, (c x).ValidAt (z x)) (hl : Schedules M L) (hs : l ∈ L)
    (hp : Run (Meter (portSpace d) (data c z)) l P) :
    Run (Receiver c z) l P :=
  hp.transfer (fun i hi _ _ _ h => h.receiver ha ho hc (hl.positive _ hs i hi))

theorem circuit_ten (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (hc : ∀ x, (c x).ValidAt (z x)) (hl : Schedules M L) (v : E)
    {A : E →L[ℝ] Sq d ℂ} (hf : ∀ y, HasDerivAt (StopBridge.line y (data c z)) (A y) 0) :
    let J := optimum (portSpace d) (data c z) L v
    let u := two (portSpace d) (data c z) A v
    ∃ l ∈ L, ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Run (Receiver c z) l P ∧ Laboratory (portSpace d) (data c z) L P ∧
      Declared.cost u l = best L u ∧ J/10 ≤ best L u ∧ best L u ≤ earned P v ∧ earned P v ≤ J := by
  let _ := history_nonempty d ha ho
  have h : Surface (portSpace d) (data c z) A :=
    ⟨portSpace_traceless _,fun x => (c x).physical _ (hc x),hf⟩
  obtain ⟨l,hs,Ω,_,P,hp,hr,he,hj,hb,hu⟩ := h.reset_ten hl v
  exact ⟨l,hs,Ω,_,P,hp.receiver ha ho hc hl hs,hr,he,hj,hb,hu⟩

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.Meter.receiver
#print axioms QuantumLearning.Reset.Precision.circuit_ten
