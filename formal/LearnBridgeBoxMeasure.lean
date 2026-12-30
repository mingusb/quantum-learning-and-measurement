import LearnBridgeRefine
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exact Lebesgue normalization of each time cell and rectangle
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {n m k : ℕ} {T h : ℝ}

theorem cell_volume (T : ℝ) (i : Fin m) :
    volume (cell T i) = ENNReal.ofReal (step T m) := by
  rw [cell, Real.volume_Ico]
  congr 1
  ring

theorem box_volume (T : ℝ) (r : Cells n m) :
    volume (box T r) = ENNReal.ofReal (step T m) ^ n := by
  rw [box, volume_pi, Measure.pi_pi]
  simp [cell_volume]

theorem box_real (hT : 0 < T) (hm : 0 < m) (r : Cells n m) :
    volume.real (box T r) = step T m ^ n := by
  rw [Measure.real, box_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal (step_pos hT hm).le]

def distribution (T : ℝ) (r : Cells n m) (i : Fin n) : Measure ℝ :=
  (ENNReal.ofReal (step T m))⁻¹ • volume.restrict (cell T (r i))

theorem distribution_prob (hT : 0 < T) (hm : 0 < m) (r : Cells n m) (i : Fin n) :
    IsProbabilityMeasure (distribution T r i) where
  measure_univ := by
    simp only [distribution, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, cell_volume]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (step_pos hT hm))
      ENNReal.ofReal_ne_top

theorem normalize (hT : 0 < T) (hm : 0 < m) (r : Cells n m) :
    volume.restrict (box T r) =
      (ENNReal.ofReal (step T m))^n • Measure.pi (distribution T r) := by
  have : ∀ i, IsProbabilityMeasure (distribution T r i) := distribution_prob hT hm r
  rw [box, volume_pi, Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s _
  have hh := ENNReal.ofReal_ne_zero_iff.mpr (step_pos hT hm)
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [distribution, smul_apply, smul_eq_mul, Finset.prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hh ENNReal.ofReal_ne_top,
    one_pow, one_mul]

theorem box_integral (hT : 0 < T) (hm : 0 < m) (r : Cells n m) (F : (Fin n → ℝ) → ℝ) :
    ∫ x in box T r, F x = step T m ^ n * ∫ x, F x ∂Measure.pi (distribution T r) := by
  rw [normalize hT hm, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (step_pos hT hm).le, smul_eq_mul]

#print axioms normalize
#print axioms box_integral

end QuantumLearning.Control.Mesh
