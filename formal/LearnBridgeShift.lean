import LearnBridgeBoolean

/-!
# A random signed translation of the coordinate basis
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace QuantumLearning.ProductTest.Sharp

abbrev V (I : Type*) := EuclideanSpace ℝ I
abbrev X (I : Type*) := I × (I → Bool)

variable {I : Type*} [DecidableEq I] [Fintype I] [AddGroup I]

def shiftLinear (x : X I) : V I →ₗ[ℝ] V I where
  toFun w := WithLp.toLp 2 (fun i => pm (x.2 i) * w (i + x.1))
  map_add' u v := by
    apply PiLp.ext
    intro i
    simp [mul_add]
  map_smul' a u := by
    apply PiLp.ext
    intro i
    simp [mul_left_comm]

def shift (x : X I) := (shiftLinear x).toContinuousLinearMap

omit [DecidableEq I] in
theorem shift_entry (x : X I) (w : V I) (i : I) :
    shift x w i = pm (x.2 i) * w (i + x.1) := rfl

omit [DecidableEq I] in
theorem shift_norm (x : X I) (w : V I) : ‖shift x w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp_rw [shift_entry, Real.norm_eq_abs, abs_mul, pm_abs, one_mul]
  exact Equiv.sum_comp (Equiv.addRight x.1) (fun i => |w i|^2)

omit [DecidableEq I] in
theorem shift_bound (x : X I) : ‖shift x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [shift_norm, one_mul]


omit [DecidableEq I] in
theorem shift_form (x : X I) (v w : V I) :
    ⟪v,shift x w⟫ = ∑ i, pm (x.2 i) * (v i * w (i + x.1)) := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply, shift_entry]
  ring

theorem shift_second (v w : V I) :
    (flat (X I)).avg (fun x => ⟪v,shift x w⟫^2) =
      (Fintype.card I : ℝ)⁻¹ * ‖v‖^2 * ‖w‖^2 := by
  rw [flat_prod]
  simp_rw [shift_form, boolean_square]
  rw [Law.sum_avg]
  simp_rw [mul_pow, Law.left]
  have hh (i : I) : (flat I).avg (fun j => w (i + j)^2) =
      (Fintype.card I : ℝ)⁻¹ * ‖w‖^2 := by
    rw [flat_avg, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.addLeft i) (fun j => w j^2))
  simp_rw [hh, ← Finset.sum_mul]
  rw [EuclideanSpace.norm_sq_eq v]
  simp_rw [Real.norm_eq_abs, sq_abs]
  ring

#print axioms shift_bound
#print axioms shift_second

end QuantumLearning.ProductTest.Sharp
