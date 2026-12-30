import LearnBridgeIntegrals
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# A simultaneous change of variables in the private columns

The Jacobian is the squared complex determinant to the number of
columns. The calculation is on the underlying real Euclidean space.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory
open scoped Kronecker

variable {D : Type*} [Fintype D] [DecidableEq D] {l t : ℕ}

def transform (l : ℕ) (A : Mat D) : Grid D l →ₗ[ℂ] Grid D l :=
  (A ⊗ₖ (1 : Mat (Fin l))).toLpLin 2 2

theorem transform_rect (A : Mat D) (x : Grid D l) :
    rect (transform l A x) = A * rect x := by
  ext i j
  simp only [rect, of_apply, transform, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.mul_apply]
  simp [mul_ite, ite_mul]

theorem transform_gram (A : Mat D) (x : Grid D l) :
    gram (transform l A x) = A * gram x * star A := by
  unfold gram
  rw [transform_rect, conjTranspose_mul, star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem transform_raw (A : Mat D) (x : Grid D l) (t : ℕ) :
    raw t (transform l A x) = copies t A * raw t x * star (copies t A) := by
  unfold raw
  rw [transform_gram, copies_mul, copies_mul, star_eq_conjTranspose, copies_star,
    star_eq_conjTranspose]

theorem transform_det (l : ℕ) (A : Mat D) :
    LinearMap.det ((transform l A).restrictScalars ℝ) = Complex.normSq A.det ^ l := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, transform,
    LinearMap.det_toLpLin, det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin, map_pow]

theorem substitute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Grid D l → E} (hf : Continuous f) {A : Mat D} (ha : 0 < Complex.normSq A.det) :
    ∫ x, f x = Complex.normSq A.det ^ l • ∫ x, f (transform l A x) := by
  let L := (transform l A).restrictScalars ℝ
  have hd : 0 < LinearMap.det L := by rw [show L = _ from rfl, transform_det]; positivity
  have hm := integral_map (μ := volume) L.continuous_of_finiteDimensional.aemeasurable
    hf.aestronglyMeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd.ne', integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hd)] at hm
  change (∫ x, f x) = Complex.normSq A.det ^ l • ∫ x, f (L x)
  rw [← hm, ← transform_det l A]
  exact (smul_inv_smul₀ hd.ne' _).symm

#print axioms transform_gram
#print axioms transform_det
#print axioms substitute

end QuantumLearning.Block.Learn
