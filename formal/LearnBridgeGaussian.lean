import LearnBridgeRows
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The Gaussian reference law on rectangular matrices

The columns have independent complex standard normal entries.  We use
the normalized radial density on the entire Euclidean space, so that
the angular and radial parts need never be separated.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

abbrev Grid (D : Type*) (l : ℕ) := EuclideanSpace ℂ (D × Fin l)

variable {D : Type*} [Fintype D] [DecidableEq D] {l t : ℕ}

def rect (x : Grid D l) : Matrix D (Fin l) ℂ := Matrix.of (fun i j => x (i,j))

def gram (x : Grid D l) : Mat D := rect x * (rect x)ᴴ

def unroll (G : Matrix D (Fin l) ℂ) : Grid D l :=
  WithLp.toLp 2 (fun p => G p.1 p.2)

omit [Fintype D] [DecidableEq D] in
theorem rect_unroll (G : Matrix D (Fin l) ℂ) : rect (unroll G) = G := rfl

omit [Fintype D] [DecidableEq D] in
theorem continuous_rect : Continuous (rect : Grid D l → Matrix D (Fin l) ℂ) :=
  continuous_matrix fun i j => PiLp.continuous_apply 2 _ (i,j)

omit [Fintype D] [DecidableEq D] in
theorem continuous_gram : Continuous (gram : Grid D l → Mat D) :=
  continuous_rect.matrix_mul continuous_rect.matrix_conjTranspose

omit [Fintype D] [DecidableEq D] in
theorem gram_nonneg (x : Grid D l) : 0 ≤ gram x :=
  (posSemidef_self_mul_conjTranspose _).nonneg

omit [DecidableEq D] in
theorem gram_trace (x : Grid D l) : Matrix.trace (gram x) = (‖x‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Matrix.trace, gram, rect, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    of_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

theorem norm_le_trace {A : Mat D} (ha : 0 ≤ A) : ‖A‖ ≤ (Matrix.trace A).re := by
  have h := Matrix.nonneg_iff_posSemidef.mp ha
  have ht := (Complex.nonneg_iff.mp h.trace_nonneg).1
  let U : Mat D := h.isHermitian.eigenvectorUnitary
  let v := fun i => (h.isHermitian.eigenvalues i : ℂ)
  have hu : U * star U = 1 := Unitary.coe_mul_star_self _
  have hdiag : diagonal v ≤ algebraMap ℝ (Mat D) (Matrix.trace A).re := by
    rw [Matrix.le_iff, Matrix.algebraMap_eq_diagonal, diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun i => ?_
    change 0 ≤ Complex.ofReal (Matrix.trace A).re - Complex.ofReal (h.isHermitian.eigenvalues i)
    rw [sub_nonneg]
    norm_cast
    rw [h.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    change h.isHermitian.eigenvalues i ≤ ∑ x, h.isHermitian.eigenvalues x
    exact single_le_sum
      (f := h.isHermitian.eigenvalues) (fun i _ => h.eigenvalues_nonneg i) (mem_univ i)
  rw [CStarAlgebra.norm_le_iff_le_algebraMap A ht ha]
  have hs := star_right_conjugate_le_conjugate hdiag U
  rw [← Algebra.commutes (Matrix.trace A).re U, mul_assoc (algebraMap ℝ (Mat D) _), hu, mul_one] at hs
  exact (show A = U * diagonal v * star U from h.isHermitian.spectral_theorem).le.trans hs

theorem gram_copies_norm (x : Grid D l) (t : ℕ) :
    ‖copies t (gram x)‖ ≤ (‖x‖ ^ 2) ^ t := by
  apply (norm_le_trace (copies_nonneg t (gram_nonneg x))).trans
  rw [copies_trace, gram_trace, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re]

def ginibre (D : Type*) [Fintype D] (l : ℕ) : Measure (Grid D l) :=
  volume.tilted fun x => -‖x‖ ^ 2

omit [DecidableEq D]

theorem radial {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Grid D l => Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (a : ℂ)) (by simpa using ha) 0 (0 : Grid D l)
  simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.norm_exp, Complex.ofReal_re] using h.norm

theorem radial_unit :
    Integrable (fun x : Grid D l => Real.exp (-‖x‖ ^ 2)) volume := by
  simpa only [neg_one_mul] using radial (D := D) (l := l) (a := 1) zero_lt_one

instance ginibre_probability : IsProbabilityMeasure (ginibre D l) :=
  isProbabilityMeasure_tilted (f := fun x : Grid D l => -‖x‖ ^ 2) radial_unit

theorem ginibre_dominates : (volume : Measure (Grid D l)) ≪ ginibre D l :=
  absolutelyContinuous_tilted (f := fun x : Grid D l => -‖x‖ ^ 2) radial_unit

#print axioms norm_le_trace
#print axioms gram_copies_norm
#print axioms ginibre_probability
#print axioms ginibre_dominates

end QuantumLearning.Block.Learn
