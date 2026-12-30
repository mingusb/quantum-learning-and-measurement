import CertFiniteDiscard

/-!
# The two-outcome sign observable on an arbitrary register
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)
variable {V : Matrix D J ℂ} {K : κ → Mat D} {r : Ket D}

variable {ρ : Mat (Lab J)} {o : Aux D → Lab J}

def swapPair (a b : D) : Mat D :=
  Matrix.single a b 1 + Matrix.single b a 1

omit [Fintype D] in
theorem pair_selfadjoint (a b : D) : (swapPair a b).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [swapPair,add_comm]

theorem swap_cube {a b : D} (h : a ≠ b) :
    swapPair a b * swapPair a b * swapPair a b = swapPair a b := by
  simp only [swapPair,Matrix.add_mul,Matrix.mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ h,Matrix.single_mul_single_of_ne _ _ _ _ h.symm,
    Matrix.single_mul_single_same,one_mul,zero_add,add_zero]

theorem cubic_positive (ha : A.IsHermitian) (hc : A*A*A=A) :
    (1-A).PosSemidef := by
  have hh := posSemidef_conjTranspose_mul_self (1-A*A)
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,ha.eq,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc (A*A),hc,sub_self,sub_zero] at hh
  have hz := hh.add (posSemidef_conjTranspose_mul_self (1-A))
  rw [conjTranspose_sub,conjTranspose_one,ha.eq,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one] at hz
  have he : 1-A*A + (1-A-(A-A*A)) = (2:ℂ) • (1-A) := by rw [two_smul]; abel
  rw [he] at hz
  have hp := hz.smul (show (0:ℂ) ≤ (2:ℂ)⁻¹ by positivity)
  rwa [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at hp

def minusEffect (a b : D) := (2:ℂ)⁻¹ • (1-swapPair a b)

theorem sign_effect {a b : D} (h : a ≠ b) :
    (minusEffect a b).PosSemidef ∧ (1-minusEffect a b).PosSemidef := by
  have hh := pair_selfadjoint a b
  have he := swap_cube h
  refine ⟨(cubic_positive hh he).smul (by positivity),?_⟩
  have ht : -swapPair a b * -swapPair a b * -swapPair a b = -swapPair a b := by
    rw [neg_mul_neg,mul_neg,he]
  have hi : 1 - minusEffect a b = (2:ℂ)⁻¹ • (1- -swapPair a b) := by
    rw [minusEffect,sub_eq_iff_eq_add,← smul_add,sub_neg_eq_add]
    rw [show 1+swapPair a b + (1-swapPair a b) = (2:ℂ) • (1:Mat D) by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [hi]
  exact (cubic_positive hh.neg ht).smul (by positivity)

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.pair_selfadjoint
#print axioms Phase.Certification.Finite.swap_cube
#print axioms Phase.Certification.Finite.cubic_positive
#print axioms Phase.Certification.Finite.sign_effect

