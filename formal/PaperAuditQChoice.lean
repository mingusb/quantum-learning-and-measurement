import PaperAuditQDesign
import WordSelectionFisher
import WordSelectionQueryCount

/-!
# Choosing and measuring a word

The guarantee covers an empty selected sequence. In the search, the
initial weight call is counted separately from the threshold tests.
-/

noncomputable section
open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

namespace QuantumLearning.RepeatedReadout
open CombFactor WordBinary WordFamily WordSelection

variable {ι Ω : Type} [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    {P : ι → List Port} {D : ∀ i, Sq (P i) ℂ} {f : ℝ → ∀ i, Sq (P i) ℂ} {l t u : ℝ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (portSpace (P i)) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)

include ha ho ht hp hf

theorem fixed_estimation (slots : Ω → Finset ι) :
    let S := spaces P
    ∃ (w : Ω) (J : ℝ),
      benchmark slots S (f t) D = WordFamily.score S (f t) D (slots w) ∧
      Frozen (fun i : slots w => P i) (fun x => onWord (slots w) (f x)) l t u J ∧
      J ∈ values slots S f t ∧ benchmark slots S (f t) D ≤ J ∧
      J ≤ optimum slots S f t ∧ optimum slots S f t / 10 ≤ J := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨w,d,hw,hj⟩ := fixed_choice (S := spaces P) (f := f) (fun i => portSpace_traceless _)
    ht hp hf slots
  exact ⟨w,d.earned,hw,design_frozen ha ho ht hp d,hj⟩

theorem scheduled_estimation {slots : Ω → Finset ι} {α : ℝ} (O : Scheduler slots α)
    {b : ℕ} (hm : ∀ w, (slots w).card ≤ b) :
    let S := spaces P
    ∃ V U, (∀ i, f t i = V i * (V i)ᴴ) ∧
      (∀ i, Base (S i) (f t i) (D i) (V i) (U i)) ∧
      let w := schedule O S (f t) D V U b
      ∃ qs q J, Trace (testScale O S V U) (steps b)
        (initial O S (f t) D, initialWord O S (f t) D) qs (q,w) ∧
        qs.length + 1 = steps b + 1 ∧
        Frozen (fun i : slots w => P i) (fun x => onWord (slots w) (f x)) l t u J ∧
        J ∈ values slots S f t ∧ α^2 * optimum slots S f t / 10 ≤ J := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨V,U,hV,hU,d,hj⟩ := fisher_tenth (S := spaces P) (f := f) (fun i => portSpace_traceless _)
    ht hp hf O hm
  let ask := testScale O (spaces P) V U
  let start := (initial O (spaces P) (f t) D,initialWord O (spaces P) (f t) D)
  obtain ⟨qs,hr,hq⟩ := schedule_calls ask (steps b) start
  exact ⟨V,U,hV,hU,qs,(search ask (steps b) start).1,d.earned,hr,
    congrArg (·+1) hq,design_frozen ha ho ht hp d,hj⟩

#print axioms fixed_estimation
#print axioms scheduled_estimation
end QuantumLearning.RepeatedReadout
