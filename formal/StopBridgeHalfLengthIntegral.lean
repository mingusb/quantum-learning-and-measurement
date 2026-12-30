import StopBridgeHalfSubstitution
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

variable {G : ℝ → ℝ≥0∞} {H : ℂ → ℝ≥0∞}

def boundaryIntegral (H : ℂ → ℝ≥0∞) :=
  (∫⁻ t in Set.Icc (-8:ℝ) 8, H t) +
    ENNReal.ofReal 8 * ∫⁻ t in Set.Icc (0:ℝ) π, H (rim t)

def targetIntegral (H : ℂ → ℝ≥0∞) := ∫⁻ t in Set.Icc (3:ℝ) 4, H t

def gradient (H : ℂ → ℝ≥0∞) (w : ℂ) := ENNReal.ofReal (1/‖w‖^2) * H w

theorem interval_lower (H : ℂ → ℝ≥0∞) :
    ENNReal.ofReal (3/16) * targetIntegral H ≤ boundary H := by
  rw [targetIntegral,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (le_add_right (le_refl (lineMeasure H)))
  refine le_trans ?_ (lintegral_mono_set (f:=fun t => ENNReal.ofReal (lineWeight t) * H t)
    (Set.Icc_subset_Icc (by norm_num : (-8:ℝ) ≤ 3) (by norm_num : (4:ℝ) ≤ 8)))
  exact setLIntegral_mono' measurableSet_Icc fun t ht =>
    mul_le_mul' (ENNReal.ofReal_le_ofReal (lineWeight_lower ht)) le_rfl

theorem line_bound (H : ℂ → ℝ≥0∞) :
    lineMeasure H ≤ ENNReal.ofReal 8 * ∫⁻ t in Set.Icc (-8:ℝ) 8, gradient H t := by
  rw [lineMeasure,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [gradient,← mul_assoc,← ENNReal.ofReal_mul (by norm_num),Complex.norm_real,
    Real.norm_eq_abs,sq_abs,← mul_div_assoc,mul_one]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((lineWeight_upper t).trans
    (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))) le_rfl

theorem arc_bound (H : ℂ → ℝ≥0∞) :
    arcMeasure H ≤ ENNReal.ofReal 8 *
      (ENNReal.ofReal 8 * ∫⁻ t in Set.Icc (0:ℝ) π, gradient H (rim t)) := by
  rw [arcMeasure,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [gradient,rim_norm,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),show (8:ℝ)*8*(1/8^2) = 1 by norm_num]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (sin_le_one _)) le_rfl

theorem boundary_bound (H : ℂ → ℝ≥0∞) :
    boundary H ≤ ENNReal.ofReal 8 * boundaryIntegral (gradient H) := by
  rw [boundary,boundaryIntegral,mul_add]
  exact add_le_add (line_bound _) (arc_bound _)

#print axioms interval_lower
#print axioms boundary_bound
end Local
end Phase.Certification.Integrated
