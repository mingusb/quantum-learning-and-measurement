import StopBridgePoissonJensen
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

def circle (t : ℝ) := circleMap 0 1 t
def angles : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * π))

def gap (t : ℝ) := 1 - cos t
def density (t : ℝ) := (2 * π)⁻¹ / gap t
def radial (r t : ℝ) := (2 * π)⁻¹ * ((1 + r) / ((1-r)^2 + 2*r*gap t))
def band (r : ℝ) := 0 < r ∧ r < 1

theorem circle_exp (t : ℝ) : circle t = Complex.exp (t * Complex.I) := by
  rw [circle,circleMap_zero,Complex.ofReal_one,one_mul]

theorem circle_continuous : Continuous circle := continuous_circleMap _ _

theorem circle_sphere (t : ℝ) : circle t ∈ sphere (0:ℂ) 1 :=
  circleMap_mem_sphere _ zero_le_one _

theorem circle_norm (t : ℝ) : ‖circle t‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using circle_sphere t

theorem circle_re (t : ℝ) : (circle t).re = cos t := by
  rw [circle,circleMap_zero_re,one_mul]

theorem gap_nonneg (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (cos_le_one _)

theorem density_nonneg (t : ℝ) : 0 ≤ density t :=
  div_nonneg (by positivity) (gap_nonneg _)

theorem radial_nonneg (hr : band r) (t : ℝ) : 0 ≤ radial r t := by
  have hh := gap_nonneg t
  have hp := hr.1
  unfold radial
  positivity

theorem band.ball (hr : band r) : (r:ℂ) ∈ Metric.ball 0 1 := by
  rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
  exact hr.2

theorem denominator (t r : ℝ) :
    ‖circle t - r‖ ^ 2 = (1-r)^2 + 2*r*gap t := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,circle_norm,
    Complex.normSq_ofReal,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    circle_re,gap]
  ring

theorem poisson_radial (hr : band r) (t : ℝ) :
    radial r t = ((2*π)⁻¹ / (1-r)) * poissonKernel 0 (r:ℂ) (circle t) := by
  rw [radial,poissonKernel_def,sub_zero,sub_zero,denominator,circle_norm,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,one_pow,show 1-r^2=(1-r)*(1+r) by ring]
  rw [← mul_div_assoc,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr hr.2).ne']

#print axioms denominator
#print axioms poisson_radial
end Phase.Certification.Integrated
