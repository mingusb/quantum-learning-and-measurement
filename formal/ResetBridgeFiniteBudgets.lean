import ResetBridgeFiniteReadout
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
variable {e : history p ≃ B × T × A}
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}

def fixed (p : List Port) (R : ℕ) (ε η : ℝ) : Set ℕ :=
  {N | ∃ t n : ℕ, 0 < t ∧ t ≤ R ∧ n*t ≤ N ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (L : Readout (history p) t Ω)
      (Y : (Fin n → Ω) → Sq p ℂ), (∀ w, Physical p (Y w)) ∧
      ∀ Z, Physical p Z → 1 - η ≤
        Block.Learn.chance (results L Z) (fun w => Forecast p Z (Y w) ε)}

def permitted (pre : Earlier T) (e : history p ≃ B × T × A)
    (R : ℕ) (ε η : ℝ) : Set ℕ :=
  {N | ∃ n, n ≤ N ∧ ∃ (I : Type) (_ : MeasurableSpace I) (Y : I → Sq p ℂ),
      Measurable Y ∧ (∀ y, Physical p (Y y)) ∧
      ∃ (q : Source B (T × A) → Set I → ℝ) (h : Interactive (pre.start A) R n q),
        ∀ X : Source B (T × A), 1 - η ≤
          (h.simulate.law X).real {y | Forecast p (arrange e X.val) (Y y) ε}}

theorem Corresponds.allowed (h : Corresponds pre e)
    (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) :
    fixed p R ε η ⊆ permitted pre e R ε η := by
  rintro N ⟨t,n,_,ht,hn,Ω,_,L,Y,hy,hs⟩
  let I := Fin n → Ω
  let : MeasurableSpace I := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let L' := reroute e.symm L
  have hh := fixed_tree L' pre ht (id : I → I)
  refine ⟨n*t, hn, I, inferInstance, Y, measurable_of_finite _, hy, _, hh, ?_⟩
  intro X
  have hp := (physical_iff hi ho).mpr ((h _).mp (pre.of_device X.property))
  have hr : (L'.law X.val : I → ℝ) = results L (arrange e X.val) := by
    have he := reroute_law (n := n) e.symm L (arrange e X.val)
    rw [reverse] at he
    exact he
  rw [Learner.law_real _ _ (by trivial)]
  change 1 - η ≤ Block.Learn.chance (L'.law X.val)
    (fun w : I => Forecast p (arrange e X.val) (Y w) ε)
  rw [hr]
  exact hs _ hp

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.Corresponds.allowed
