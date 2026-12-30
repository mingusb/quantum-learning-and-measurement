import CertFiniteIso

/-!
# First and second moments of the complex row sum
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D]

def rowSum (f : D → ℂ) (x : Draw D) := ∑ i, phase (x i)*f i
def energy (f : D → ℂ) := ∑ i, ‖f i‖^2
def cross (x : Draw D) (i j : D) := phase (x i) * conj (phase (x j))

omit [DecidableEq D] in
theorem row_expand (f : D → ℂ) (x : Draw D) :
    ((‖rowSum f x‖^2:ℝ):ℂ) = ∑ i, ∑ j, cross x i j * (f i*conj (f j)) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj']
  simp only [rowSum,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,cross]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem row_average (f : D → ℂ) :
    (∑ x : Draw D, ‖rowSum f x‖^2) = count D * energy f := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,energy,Complex.ofReal_sum]
  simp only [row_expand]
  simp only [Complex.ofReal_pow]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,cross,pair_moment,Matrix.one_apply,mul_ite,
    mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Complex.mul_conj']

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.row_expand
#print axioms Phase.Certification.Finite.row_average

