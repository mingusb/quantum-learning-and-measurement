import PaperAuditHeraldRoute

/-!
# Exact identification by three ordered calls to one qutrit
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def states : Matrix Port Label ℂ := Matrix.of fun i g => experiment g i

lemma term (i : Port) (g k : Label) :
    (statesᴴ) g i * states i k =
    ((1-(w:ℂ))/(3*489^6))* ((raw3 g i.1 i.2 * raw3 k i.1 i.2 : ℤ) : ℂ)
    + ((w:ℂ)/(3*489^2))* ((raw g i.1 i.2 * raw k i.1 i.2 : ℤ) : ℂ)
    + ((direct*rotated)/(3*489^4))*
      (((raw3 g i.1 i.2 * raw k i.1 i.2 : ℤ) : ℂ)
      - ((raw g i.1 i.2 * raw3 k i.1 i.2 : ℤ) : ℂ)) := by
  simp only [states,conjTranspose_apply,of_apply,experiment_eq,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,ket,cube,star_mul',star_add,rotated_imag,direct_real]
  simp only [gate,of_apply,Complex.star_def,map_div₀,map_intCast,map_ofNat,map_pow,Complex.conj_ofReal]
  push_cast
  rw [mul_mul_mul_comm,← sq,f_sq_complex]
  have h₁ := direct_sq
  push_cast at h₁
  linear_combination
    ((raw3 g i.1 i.2:ℂ)*raw3 k i.1 i.2)/(3*489^6) * h₁ -
    ((raw g i.1 i.2:ℂ)*raw k i.1 i.2)/(3*489^2) * rotated_sq

theorem distinguish : statesᴴ * states = 1 := by
  ext g k
  rw [Matrix.mul_apply]
  simp only [term,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,← Int.cast_sum,mixed_cancel,sub_self,mul_zero,add_zero,
    first_norm,third_norm,Matrix.one_apply]
  split <;> norm_num [w]

#print axioms term
#print axioms distinguish
end QuantumLearning.GateTetra.Herald
