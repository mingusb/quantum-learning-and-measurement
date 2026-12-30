import BlockBellTest
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# Trace norm and finite measurements

The norm is the trace of the positive square root of X†X. For Hermitian
X it is the sum of absolute eigenvalues. Every finite measurement has
ℓ¹ norm at most this amount, and a two-outcome measurement attains it.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {D Ω : Type*} [Fintype D] [DecidableEq D] [Fintype Ω] {X : Mat D}

def traceNorm (X : Mat D) := (Matrix.trace (CFC.abs X)).re

theorem traceNorm_nonneg (X : Mat D) : 0 ≤ traceNorm X :=
  (Complex.nonneg_iff.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)).trace_nonneg).1

theorem abs_rotate (h : IsSelfAdjoint X) (s : Resolution X) :
    CFC.abs X = s.rotate (fun i => (Complex.ofReal |s.ev i|)) := by
  have he : s.rotate (fun i => (s.ev i : ℂ)) = X := by
    rw [Resolution.rotate, ← s.eig, mul_assoc, s.right, mul_one]
  apply CFC.sqrt_unique
  · rw [s.rotate_mul, h.star_eq]
    conv_rhs => rw [← he, s.rotate_mul]
    simp only [← sq, ← Complex.ofReal_pow, sq_abs]
  · have hd : 0 ≤ (fun i => (Complex.ofReal |s.ev i|)) := fun i => by
      change (0 : ℂ) ≤ (Complex.ofReal |s.ev i|)
      simp
    exact ((Matrix.PosSemidef.diagonal hd).mul_mul_conjTranspose_same s.U).nonneg

theorem traceNorm_eq (h : IsSelfAdjoint X) (s : Resolution X) :
    traceNorm X = ∑ i, |s.ev i| := by
  rw [traceNorm, abs_rotate h s, Resolution.rotate, trace_mul_cycle, s.left, one_mul,
    trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem effect_bound (hx : IsSelfAdjoint X) {E : Mat D} (he : 0 ≤ E) :
    |pair E X| ≤ pair E (CFC.abs X) := by
  have hi : 0 ≤ CFC.abs X - X := by
    rw [CFC.abs_sub_self X hx, two_smul]
    exact add_nonneg (CFC.negPart_nonneg _) (CFC.negPart_nonneg _)
  have hj : 0 ≤ CFC.abs X + X := by
    rw [CFC.abs_add_self X hx, two_smul]
    exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)
  have h₁ := (Complex.nonneg_iff.mp (Registers.trace_positive he hi)).1
  have h₂ := (Complex.nonneg_iff.mp (Registers.trace_positive he hj)).1
  rw [mul_sub, trace_sub, Complex.sub_re] at h₁
  rw [mul_add, trace_add, Complex.add_re] at h₂
  rw [pair, pair, abs_le]
  exact ⟨neg_le_iff_add_nonneg'.mpr h₂, sub_nonneg.mp h₁⟩

theorem measurement_bound (hx : IsSelfAdjoint X) (F : Ω → Mat D)
    (hf : ∀ y, 0 ≤ F y) (ht : ∑ y, F y = 1) :
    ∑ y, |pair (F y) X| ≤ traceNorm X := by
  apply (sum_le_sum fun y _ => effect_bound hx (hf y)).trans
  unfold pair
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ht, one_mul]
  exact le_rfl

theorem binary_bound (hx : IsSelfAdjoint X) {E F : Mat D}
    (he : 0 ≤ E) (hf : 0 ≤ F) (ht : E + F = 1) :
    |pair E X| + |pair F X| ≤ traceNorm X := by
  apply (add_le_add (effect_bound hx he) (effect_bound hx hf)).trans
  unfold pair
  rw [← Complex.add_re, ← trace_add, ← add_mul, ht, one_mul]
  exact le_rfl

/-- The Helstrom measurement. -/
theorem helstrom (hx : IsSelfAdjoint X) :
    ∃ E : Mat D, IsStarProjection E ∧
      |pair E X| + |pair (1 - E) X| = traceNorm X := by
  let s := Resolution.ofHermitian hx.isHermitian
  let u := univ.filter fun i => 0 ≤ s.ev i
  let E := s.cut u
  have he : IsStarProjection E := s.cut_projection u
  have hsign : E - (1 - E) = s.rotate s.signs := by
    have h₁ : s.rotate (fun _ => 1) = 1 := by
      rw [Resolution.rotate, diagonal_one, mul_one, s.right]
    rw [← h₁]
    unfold E Resolution.cut Resolution.rotate
    rw [← sub_mul, ← mul_sub, diagonal_sub, ← sub_mul, ← mul_sub, diagonal_sub]
    congr 3
    funext i
    by_cases h : 0 ≤ s.ev i <;> simp [u, Resolution.signs, h]
  refine ⟨E, he, le_antisymm (binary_bound hx he.nonneg he.one_sub_nonneg
    (add_sub_cancel _ _)) ?_⟩
  rw [traceNorm_eq hx s, ← s.sign_trace]
  change pair (s.rotate s.signs) X ≤ _
  rw [← hsign, pair_sub_left]
  exact (le_abs_self _).trans (abs_sub _ _)

end Lower

#print axioms Lower.traceNorm_eq
#print axioms Lower.measurement_bound
#print axioms Lower.helstrom

end QuantumLearning.Block

