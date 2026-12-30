import WordFamilyBase
import WordSpectralFamilyRoot

/-!
# Pulling a measurement back through an arbitrary output operation
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperAudit.Output
open QuantumLearning.WordSpectral

variable {a b k y : Type} [Fintype a] [Fintype b] [Fintype k]

def effect (K : k → Matrix b a ℂ) (M : Mat b) : Mat a :=
  ∑ j, (K j)ᴴ * M * K j

omit [Fintype a] in
theorem positive (K : k → Matrix b a ℂ) {M : Mat b} (h : M.PosSemidef) :
    (effect K M).PosSemidef :=
  posSemidef_sum _ fun j _ => h.conjTranspose_mul_mul_same (K j)

theorem move (K : k → Matrix b a ℂ) (M : Mat b) (X : Mat a) :
    (effect K M * X).trace = (M * operators K X).trace := by
  simp only [effect, operators, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ((K j)ᴴ * (M * (K j * X))).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

variable [Fintype y] [DecidableEq b]

theorem total (K : k → Matrix b a ℂ) {M : y → Mat b} (hm : ∑ t, M t = 1)
    (X : Mat a) : ∑ t, (effect K (M t) * X).trace = (operators K X).trace := by
  simp_rw [move]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hm, Matrix.one_mul]

end QuantumLearning.PaperAudit.Output

#print axioms QuantumLearning.PaperAudit.Output.positive
#print axioms QuantumLearning.PaperAudit.Output.move
#print axioms QuantumLearning.PaperAudit.Output.total
