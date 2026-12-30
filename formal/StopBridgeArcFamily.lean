import StopBridgeArcZeros
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

variable {ι : Type} [Fintype ι] {p : ι → ℝ} {F : ι → ℂ → ℂ}

def charge (p : ι → ℝ) (F : ι → ℂ → ℂ) (t : ℝ) :=
  ∑ i, p i * -log ‖F i (circle t)‖

def approach (p : ι → ℝ) (F : ι → ℂ → ℂ) (r : ℝ) :=
  ∑ i, p i * rate (F i) r

def budget (p : ι → ℝ) (F : ι → ℂ → ℂ) :=
  ∑ i, p i * (deriv (F i) 1).re

structure Family (p : ι → ℝ) (F : ι → ℂ → ℂ) : Prop where
  nonnegative : ∀ i, 0 ≤ p i
  analytic : ∀ i, Rooted (F i)
  positive : 0 ≤ᵐ[angles] charge p F

namespace Family
variable (h : Family p F)
include h

theorem measurable : Measurable (charge p F) :=
  Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (h.analytic i).analytic.log_measurable.neg

theorem limit : Tendsto (approach p F) (𝓝[<] 1) (𝓝 (budget p F)) :=
  tendsto_finsetSum _ fun i _ => (Rooted.limit (h.analytic i)).const_mul (p i)

theorem integrable (hr : band r) :
    Integrable (fun t => radial r t * charge p F t) angles := by
  simp only [charge,Finset.mul_sum,mul_left_comm (radial r _) (p _),mul_neg]
  exact integrable_finsetSum _ fun i _ =>
    ((radial_integrable hr (h.analytic i).analytic.log_integrable).const_mul _).neg

theorem integral :
    ∀ᶠ r in 𝓝[<] 1, (∫ t, radial r t * charge p F t ∂angles) ≤ approach p F r := by
  have hh := eventually_all.mpr fun i => (h.analytic i).integral
  filter_upwards [band_eventual,hh] with r hr hi
  have ht (i : ι) : Integrable (fun t => p i * (radial r t * -log ‖F i (circle t)‖))
      angles := by
    simp only [mul_neg]
    exact ((radial_integrable hr (h.analytic i).analytic.log_integrable).const_mul _).neg
  simp only [charge,Finset.mul_sum,mul_left_comm (radial r _) (p _)]
  rw [integral_finsetSum _ (fun i _ => ht i)]
  simp only [integral_const_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (h.nonnegative i)

theorem budget_nonnegative : 0 ≤ budget p F := by
  refine ge_of_tendsto h.limit ?_
  filter_upwards [band_eventual,h.integral] with r hr hi
  refine le_trans (integral_nonneg_of_ae ?_) hi
  filter_upwards [h.positive] with t ht
  exact mul_nonneg (radial_nonneg hr t) ht

theorem inequality :
    weighted (fun t => ENNReal.ofReal (charge p F t)) ≤ ENNReal.ofReal (budget p F) := by
  refine weighted_upper h.measurable.ennreal_ofReal.aemeasurable h.limit ?_
  filter_upwards [band_eventual,h.integral] with r hr hi
  rw [approached_integral hr h.positive (h.integrable hr)]
  exact ENNReal.ofReal_le_ofReal hi

#print axioms budget_nonnegative
#print axioms inequality
end Family
end Phase.Certification.Integrated
