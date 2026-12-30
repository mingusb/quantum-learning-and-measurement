import ResetBridgeTieBreak

/-!
# Norm laws for all Hermitian errors and the classical distance formula
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open QuantumLearning.Reset.Testing

noncomputable section
namespace QuantumLearning.Reset.Learning

universe u v
variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {Ω : Type v} [Fintype Ω] {pre : Earlier T}
  {E F X Y J : Mat (B × T × A)}


theorem nonnegative (pre : Earlier T) (X : Mat (B × T × A)) : 0 ≤ strategyNorm pre X := by
  simpa only [Earlier.dist,sub_zero] using pre.dist_nonneg X 0

theorem subadditive (pre : Earlier T) (X Y : Mat (B × T × A)) :
    strategyNorm pre (X+Y) ≤ strategyNorm pre X + strategyNorm pre Y := by
  simpa only [one_smul,one_mul] using strategy_convex pre
    (le_refl (0:ℝ) |>.trans zero_le_one) zero_le_one X Y

theorem homogeneous (pre : Earlier T) (hx : IsSelfAdjoint X) (a : ℝ) :
    strategyNorm pre (a • X) = |a| * strategyNorm pre X := by
  have he (E : Mat (B × T × A)) : |pair E (a • X)| = |a| * |pair E X| := by
    change |pairL E (a • X)| = |a| * |pairL E X|
    rw [map_smul,smul_eq_mul,abs_mul]
  apply le_antisymm
  · apply strategy_le_iff.mpr
    intro E F hf
    rw [he,he,← mul_add]
    exact mul_le_mul_of_nonneg_left (hf.le X) (abs_nonneg _)
  obtain ⟨E,F,h,ht⟩ := binary_attains pre hx
  rw [← ht,mul_add,← he,← he]
  exact h.le _

theorem definite (pre : Earlier T) (hx : IsSelfAdjoint X) :
    strategyNorm pre X = 0 ↔ X = 0 := by
  constructor
  · intro hz
    have h := (strategy_lower pre hx).trans_eq hz
    have hp := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg (normalized X))
    have he := Phase.trace_re_zero hp (le_antisymm h (traceNorm_nonneg _))
    have ht : normalized X = 0 := by
      rw [← star_mul_self_eq_zero,← CFC.abs_mul_abs,he,zero_mul]
    rw [normalized] at ht
    have hi : Last.invCard (B × T × A) ≠ 0 := by
      unfold Last.invCard
      exact inv_ne_zero (by positivity)
    exact (smul_eq_zero.mp ht).resolve_left hi
  rintro rfl
  exact le_antisymm ((strategy_le_op pre 0).trans_eq norm_zero) (nonnegative pre _)

theorem binary_distance (hx : pre.Deterministic X) (hy : pre.Deterministic Y) :
    IsGreatest {z : ℝ | ∃ E F, Binary pre E F ∧ |pair E X - pair E Y| = z}
      (pre.dist X Y / 2) := by
  have he (E F : Mat (B × T × A)) (h : Binary pre E F) :
      |pair E (X-Y)| + |pair F (X-Y)| = 2 * |pair E X - pair E Y| := by
    have hp : pair F X - pair F Y = -(pair E X - pair E Y) := by
      linarith only [h.pair_sum hx,h.pair_sum hy]
    rw [pair_sub,pair_sub,hp,abs_neg,two_mul]
  constructor
  · obtain ⟨E,F,h,ht⟩ := binary_attains pre (hx.1.isSelfAdjoint.sub hy.1.isSelfAdjoint)
    rw [he E F h] at ht
    exact ⟨E,F,h,by rw [Earlier.dist,← ht];ring⟩
  · rintro _ ⟨E,F,h,rfl⟩
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← he E F h]
    exact h.le _

theorem variation_distance (hx : pre.Deterministic X) (hy : pre.Deterministic Y) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (H : Ω → Mat (B × T × A)),
      Effects pre H ∧ (∑ y, |pair (H y) X - pair (H y) Y|)/2 = z} (pre.dist X Y / 2) := by
  constructor
  · obtain ⟨E,F,h,ht⟩ := binary_attains pre (hx.1.isSelfAdjoint.sub hy.1.isSelfAdjoint)
    refine ⟨Bool,inferInstance,_,Binary.bool_iff.mp h,?_⟩
    simp only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,← pair_sub,ht,Earlier.dist]
  · rintro _ ⟨_,_,H,hh,rfl⟩
    simp_rw [← pair_sub]
    exact div_le_div_of_nonneg_right (hh.le _) (by norm_num)

end QuantumLearning.Reset.Learning

#print axioms QuantumLearning.Reset.Learning.subadditive
#print axioms QuantumLearning.Reset.Learning.homogeneous
#print axioms QuantumLearning.Reset.Learning.definite
#print axioms QuantumLearning.Reset.Learning.variation_distance
