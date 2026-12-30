import PaperAuditWordOutput

/-!
# Exact agreement of measured output and test laws
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperAudit.Output
open QuantumLearning.WordFamily
open QuantumLearning.WordSpectral (operators squareRoot effect_entry)

set_option maxRecDepth 5000
set_option maxHeartbeats 930000

variable {ι Ω : Type} {n : ι → Type} {o d A : Ω → Type}
  {slots : Ω → Finset ι} {S : Stream.Spaces n}
  [Fintype Ω] [∀ i, Fintype (n i)] [DecidableEq ι] [∀ i, DecidableEq (n i)]
  [∀ w, Fintype (A w)] [∀ w, Fintype (o w)] [∀ w, Fintype (d w)]

omit [Fintype Ω] [∀ w, Fintype (A w)] [∀ i, DecidableEq (n i)] in
/-- Every slot assignment, with no restriction on how it depends on t. -/
theorem induced_law (K : Branches n slots o d) (M : ∀ w, A w → Mat (o w))
    (f : ℝ → ∀ i, Mat (n i)) (w : Ω) (y : A w) :
    law slots (induced K M) f w y = fun t =>
      (M w y * operators (K w) (Stream.tensor (onWord (slots w) (f t)))).trace.re := by
  funext t
  exact congrArg Complex.re (move _ _ _)

variable {H : ∀ w, A w → Mat (Row n (slots w))}

/-- Conversely, a test can be read in a fixed basis with precisely this record law. -/
theorem lift (h : Test slots S H) :
    ∃ K : Branches n slots A (fun w => Row n (slots w)), Normalized slots S K ∧
      ∀ w (X : Mat (Row n (slots w))) y,
        operators (K w) X y y = (H w y * X).trace := by
  refine ⟨fun w => squareRoot (H w), ?_, fun w X y => effect_entry (h.positive w) X y⟩
  intro Y hY
  simp only [Matrix.trace, diag_apply, effect_entry (h.positive _)]
  exact h.normalized Y hY

end QuantumLearning.PaperAudit.Output

#print axioms QuantumLearning.PaperAudit.Output.induced_law
#print axioms QuantumLearning.PaperAudit.Output.lift
