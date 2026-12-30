import LearnBridgeMeshMass

/-!
# Normalization and exact Gram recovery including zero-weight sites
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum
open scoped Classical
variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

variable (X : Grid A ι)

def unit (a : A) (i : ι) := (√(energy (X a)))⁻¹ • X a i

def columns (i : ι) (w : ℝ) : Fiber ι :=
  ∑ a : A, ({a.val} : Set ℝ).indicator (fun _ => unit X a i) w

theorem columns_at (a : A) (i : ι) : columns X i a.val = unit X a i := by
  simp only [columns,Set.indicator,Set.mem_singleton_iff,Subtype.val_inj]
  simp

theorem columns_strong (i : ι) : StronglyMeasurable (columns X i) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ _ =>
    stronglyMeasurable_const.indicator (measurableSet_singleton _)

theorem normalized : ∀ᵐ w ∂law X, ∑ i, ‖columns X i w‖^2 = 1 := by
  refine ae X fun a ha => ?_
  simp only [columns_at,unit,norm_smul,mul_pow,← mul_sum]
  have he : ∑ i, ‖X a i‖^2 = energy (X a) := rfl
  rw [he,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt ha.le,
    inv_mul_cancel₀ ha.ne']

theorem coefficient_at (a : A) (i j : ι) :
    energy (X a) • inner ℂ (columns X i a.val) (columns X j a.val) =
      inner ℂ (X a i) (X a j) := by
  rw [columns_at,columns_at]
  rcases eq_or_lt_of_le (energy_nn (X a)) with he|hp
  · have hi : X a i = 0 := by
      have hx := (single_le_sum (f := fun k => ‖X a k‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq he.symm
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (X a i)])
    rw [← he,zero_smul,hi,inner_zero_left]
  rw [Complex.real_smul,unit,unit,← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal]
  have hr : (energy (X a):ℂ) * ((√(energy (X a)):ℂ)⁻¹ * (√(energy (X a)):ℂ)⁻¹) = 1 := by
    rw [← sq,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt hp.le]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
  push_cast
  rw [← mul_assoc ((√(energy (X a)):ℂ)⁻¹),← mul_assoc,hr,one_mul]

#print axioms normalized
#print axioms coefficient_at

end Mesh
end Bands
end QuantumLearning.Stationary
