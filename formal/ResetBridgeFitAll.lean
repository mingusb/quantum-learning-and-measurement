import ResetBridgeFitUniform
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}


open QuantumLearning.CombFactor

theorem physical_model {P : List Port}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hn : 0 < N) (hr : 0 < R) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ (q : Instrument P (Model (portSpace P))) (model : Model (portSpace P) → Circuit P),
      Procedure P R N q ∧
      (∀ W s, (model W).ValidAt s ∧ (model W).scaled s = W.val) ∧
      ∀ (c : Circuit P) (s : ℂ), c.ValidAt s →
        q c s (miss (fun W => allUses (portSpace P) N R ξ (c.scaled s) W.val)) ≤ 2*ξ := by
  let _ := history_nonempty P ha ho
  obtain ⟨p,hp,h⟩ := simultaneous (portSpace_traceless P) hn hr hξ hξ'
  obtain ⟨q,hq,hqp⟩ := hp.implement ha ho
  choose model hm using fun W : Model (portSpace P) => portProcess_realized ha ho W.prop
  exact ⟨q,model,hq,hm,fun c s hc => by rw [hqp c s hc]; exact h _ (c.physical s hc)⟩

theorem all_schedules (hv : traceless V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ P : Eval n (Model V), Lab V R N P ∧ FiniteLaw V P ∧
      ∀ X, proc V X →
        P X (miss (fun W => ∀ (L : Set (List ℕ)) (w : ℝ), 0 ≤ w → Paths R L w →
          distance V L X W.val ≤ min 1 (multiplier (ξ/2) * dim V * √(w/N)))) ≤ ξ := by
  obtain ⟨P,hp,h⟩ := simultaneous hv hn hr (show 0 < ξ/2 by positivity) (by linarith)
  exact ⟨P,hp,hp.finite,fun _ hx => (h _ hx).trans_eq (by ring)⟩

theorem deterministic_lists (hv : traceless V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ P : Eval n (Model V), Lab V R N P ∧ ∀ X, proc V X →
      P X (miss (fun W => ∀ l : List ℕ, (∀ i ∈ l, 0 < i) →
        distance V {l} X W.val ≤ min 1 (margin (dim V) N ξ (weight R l)))) ≤ 2*ξ := by
  obtain ⟨P,hp,h⟩ := simultaneous hv hn hr hξ hξ'
  refine ⟨P,hp,fun X hx => ?_⟩
  apply hp.improve hx _ (h X hx)
  intro W hW l hl
  apply hW {l} _ (weight_nonneg _ _)
  rintro _ (rfl : _ = l)
  exact ⟨hl,le_rfl⟩

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.physical_model
#print axioms QuantumLearning.Reset.Reuse.Fit.all_schedules
#print axioms QuantumLearning.Reset.Reuse.Fit.deterministic_lists
