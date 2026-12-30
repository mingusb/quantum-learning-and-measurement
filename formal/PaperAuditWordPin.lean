import PaperAuditWordLift

/-!
# A measurement in the record basis
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.PaperAudit.Output

variable {b : Type} [Fintype b] [DecidableEq b]

def pin (j : b) : Mat b :=
  diagonal (fun i => if i = j then (1 : ℂ) else 0)

omit [Fintype b] in
theorem pin_pos (j : b) : (pin j).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ (if i = j then 1 else 0)
  split
  · exact zero_le_one
  · exact le_rfl

theorem pin_one : ∑ j : b, pin j = 1 := by
  ext i l
  by_cases e : i = l
  · subst l
    simp [Matrix.sum_apply, pin]
  · simp [Matrix.sum_apply, pin, e]

theorem pin_trace (j : b) (X : Mat b) :
    (pin j * X).trace = X j j := by
  simp [trace, pin, diagonal_mul, ite_mul]

theorem recover {X Y : Mat b} (h : ∀ E : Mat b, (X * E).trace = (Y * E).trace) :
    X = Y := by
  ext i j
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and] using
    h (Matrix.single j i 1)

end QuantumLearning.PaperAudit.Output

#print axioms QuantumLearning.PaperAudit.Output.pin_pos
#print axioms QuantumLearning.PaperAudit.Output.pin_one
#print axioms QuantumLearning.PaperAudit.Output.pin_trace
#print axioms QuantumLearning.PaperAudit.Output.recover
