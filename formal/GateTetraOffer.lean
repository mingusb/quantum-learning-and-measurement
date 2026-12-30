import GateTetraCharge
import WordFamilyTensor

/-!
# A normalized positive upper bound at the optimal price
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


def offer : Mat Space := (4 * optimum * slack)⁻¹ • book

def guess (g : Label) : Mat Space := choiOp (gate g) ⊗ₖ choiOp (gate g)

lemma guess_eq (g : Label) : guess g = pure (both g) := by
  rw [guess,pure,both,product_outer]
  rfl

lemma guess_pos (g : Label) : (guess g).PosSemidef := by
  rw [guess_eq]
  exact pure_pos _

lemma optimum_pos : 0 < optimum := by linarith [error_bounds.2]

lemma offer_pos : offer.PosSemidef :=
  book_pos.smul (show 0 ≤ (4 * optimum * slack)⁻¹ by
    exact inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) optimum_pos.le) slack_positive.le))

lemma offer_price {H : Mat Space} (h : Ordered H) : rp H offer = 1 := by
  rw [offer,rp_smul,rp,price_all h,price_scalar,inv_mul_cancel₀]
  exact (mul_pos (mul_pos (by norm_num) optimum_pos) slack_positive).ne'

lemma guess_bound (g : Label) :
    ((4 * optimum) • offer - guess g).PosSemidef := by
  have hx := (Matrix.le_iff.mp (book_dominates g)).smul
    (inv_nonneg.mpr slack_positive.le)
  rw [Complex.coe_smul,smul_sub,smul_smul,inv_mul_cancel₀ slack_positive.ne',one_smul] at hx
  rw [offer,smul_smul,guess_eq]
  have hu : 4 * optimum * (4 * optimum * slack)⁻¹ = slack⁻¹ := by
    have hh := slack_positive.ne'
    have hu := optimum_pos.ne'
    field_simp
  rwa [hu]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.guess_eq
#print axioms QuantumLearning.GateTetra.guess_pos
#print axioms QuantumLearning.GateTetra.optimum_pos
#print axioms QuantumLearning.GateTetra.offer_pos
#print axioms QuantumLearning.GateTetra.offer_price
#print axioms QuantumLearning.GateTetra.guess_bound

