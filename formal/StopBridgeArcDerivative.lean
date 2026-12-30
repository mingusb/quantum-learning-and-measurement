import StopBridgeArcMean
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

structure Rooted (f : ℂ → ℂ) : Prop where
  analytic : inside f
  anchor : f 1 = 1

theorem one_in : (1:ℂ) ∈ closedBall 0 1 := by simp [mem_closedBall]

theorem Rooted.differentiable (h : Rooted f) : DifferentiableAt ℂ f 1 :=
  (h.analytic 1 one_in).differentiableAt

theorem radial_tendsto :
    Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[<] 1) (𝓝 1) := by
  simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1)))

theorem Rooted.nonzero (h : Rooted f) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, f r ≠ 0 :=
  radial_tendsto.eventually (h.differentiable.continuousAt.eventually_ne
    (by rw [h.anchor]; exact one_ne_zero))

theorem Rooted.log_deriv (h : Rooted f) :
    HasDerivAt (fun r : ℝ => log ‖f r‖) (deriv f 1).re 1 := by
  have ha := Complex.hasDerivAt_log (z:=f 1) (by rw [h.anchor]; exact Complex.one_mem_slitPlane)
  have hh : HasDerivAt (Complex.log ∘ f) (deriv f 1) ((1:ℝ):ℂ) := by
    rw [Complex.ofReal_one]
    simpa only [h.anchor,inv_one,one_mul] using ha.comp _ h.differentiable.hasDerivAt
  simpa only [Function.comp_apply,Complex.log_re] using hh.real_of_complex

def rate (f : ℂ → ℂ) (r : ℝ) := -log ‖f r‖ / (1-r)

theorem Rooted.limit (h : Rooted f) :
    Tendsto (rate f) (𝓝[<] 1) (𝓝 (deriv f 1).re) := by
  refine (h.log_deriv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).congr' ?_
  filter_upwards with r
  rw [slope_def_field,Complex.ofReal_one,h.anchor,norm_one,Real.log_one,sub_zero,
    rate,← neg_sub 1 r,div_neg,neg_div]

theorem Rooted.integral (h : Rooted f) :
    ∀ᶠ r in 𝓝[<] 1, (∫ t, radial r t * -log ‖f (circle t)‖ ∂angles) ≤ rate f r := by
  filter_upwards [band_eventual,h.nonzero] with r hr hn
  simp only [mul_neg,integral_neg,log_integral hr,rate,neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_right (jensen h.analytic hr.ball hn)
    (sub_nonneg.mpr hr.2.le))

#print axioms Rooted.log_deriv
#print axioms Rooted.limit
#print axioms Rooted.integral
end Phase.Certification.Integrated
