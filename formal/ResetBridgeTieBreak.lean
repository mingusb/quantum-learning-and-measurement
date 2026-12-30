import ResetBridgeLearnConvex

/-!
# The unique minimum-Frobenius choice among all nearest processes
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


section
variable {n : Type u} [Fintype n] {X Y : Mat n}

def frobeniusSq (X : Mat n) : ℝ := (Xᴴ * X).trace.re

lemma frobenius_continuous : Continuous (frobeniusSq : Mat n → ℝ) := by
  unfold frobeniusSq
  fun_prop

lemma frobenius_positive (hx : X ≠ 0) : 0 < frobeniusSq X := by
  have h := posSemidef_conjTranspose_mul_self X
  apply lt_of_le_of_ne (Complex.nonneg_iff.mp h.trace_nonneg).1
  intro hz
  exact hx (conjTranspose_mul_self_eq_zero.mp (Phase.trace_re_zero h hz.symm))

lemma frobenius_mix (X Y : Mat n) {a b : ℝ} (hab : a+b=1) :
    frobeniusSq (a • X + b • Y) + a*b*frobeniusSq (X-Y) =
      a*frobeniusSq X + b*frobeniusSq Y := by
  simp only [frobeniusSq,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,
    star_trivial,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,
    trace_add,trace_sub,trace_smul,Complex.add_re,Complex.sub_re,Complex.smul_re,
    smul_eq_mul]
  linear_combination (a*(Xᴴ*X).trace.re+b*(Yᴴ*Y).trace.re)*hab

theorem frobenius_strict {S : Set (Mat n)} (hs : Convex ℝ S) :
    StrictConvexOn ℝ S frobeniusSq := by
  refine ⟨hs,?_⟩
  intro X _ Y _ hne a b ha hb hab
  have hp := mul_pos (mul_pos ha hb) (frobenius_positive (sub_ne_zero.mpr hne))
  simp only [smul_eq_mul]
  linarith only [frobenius_mix X Y hab,hp]

end

theorem unique_projection (pre : Earlier T) (J : Mat (B × T × A)) :
    ∃! X, X ∈ minimizers pre J ∧ IsMinOn frobeniusSq (minimizers pre J) X := by
  have hn : (minimizers pre J).Nonempty := Learn.nearest_exists pre J
  obtain ⟨X,hx,hm⟩ := (minimizers_compact pre J).exists_isMinOn hn
    frobenius_continuous.continuousOn
  refine ⟨X,⟨hx,hm⟩,?_⟩
  rintro Y ⟨hy,hh⟩
  exact (frobenius_strict (minimizers_convex pre J)).eq_of_isMinOn hh hm hy hx

def projection (pre : Earlier T) (J : Mat (B × T × A)) :=
  Classical.choose (unique_projection pre J).exists

theorem projection_spec (pre : Earlier T) (J : Mat (B × T × A)) :
    pre.Deterministic (projection pre J) ∧
      (∀ X, pre.Deterministic X → pre.dist J (projection pre J) ≤ pre.dist J X) ∧
      (∀ X ∈ minimizers pre J, frobeniusSq (projection pre J) ≤ frobeniusSq X) := by
  obtain ⟨⟨hp,he⟩,hm⟩ := Classical.choose_spec (unique_projection pre J).exists
  exact ⟨hp,he,isMinOn_iff.mp hm⟩

theorem projection_bound (hx : pre.Deterministic X) (J : Mat (B × T × A)) :
    pre.dist X (projection pre J) ≤ 2 * pre.dist J X := by
  apply (pre.dist_triangle X J _).trans
  rw [pre.dist_symm X J,two_mul]
  exact add_le_add le_rfl ((projection_spec pre J).2.1 _ hx)

end QuantumLearning.Reset.Learning

#print axioms QuantumLearning.Reset.Learning.frobenius_strict
#print axioms QuantumLearning.Reset.Learning.unique_projection
#print axioms QuantumLearning.Reset.Learning.projection_spec
#print axioms QuantumLearning.Reset.Learning.projection_bound
