import StopBridgeScalarEntropy
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

def errorIntegral (f : ℂ → ℂ) (r : ℝ) :=
  ∫ t, radial r t * residual (f (circle t)) ∂angles

def correction (f : ℂ → ℂ) (r : ℝ) := 2 * offset (f r) / (1-r)

def loss (f : ℂ → ℂ) (t : ℝ) := entropy (f (circle t))
def dev (f : ℂ → ℂ) (t : ℝ) := ENNReal.ofReal (residual (f (circle t)))

theorem residual_continuous : Continuous residual := by unfold residual;fun_prop

theorem boundary_continuous (hf : ContinuousOn f (closedBall 0 1)) :
    Continuous (fun t => f (circle t)) :=
  hf.comp_continuous circle_continuous fun t => sphere_subset_closedBall (circle_sphere t)

theorem boundary_nonzero (hf : inside f) (hw : w ∈ closedBall (0:ℂ) 1) (hn : f w ≠ 0) :
    ∀ᵐ t ∂angles, f (circle t) ≠ 0 := by
  have h : (closedBall (0:ℂ) 1 \ {z | f z ≠ 0}).Finite := by
    apply (isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin
    rcases AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected
        hf isPreconnected_closedBall with hf | hf
    · exact (hn (hf hw)).elim
    exact hf
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  refine measure_mono_null ?_
    ((h.countable.preimage_circleMap 0 (show (1:ℝ) ≠ 0 from one_ne_zero)).measure_zero volume)
  exact fun t ht => ⟨sphere_subset_closedBall (circle_sphere t),ht⟩

theorem real_mean (hf : inside f) (hr : band r) :
    (∫ t, radial r t * (f (circle t) - 1).re ∂angles) = (f r - 1).re / (1-r) := by
  have hh : HarmonicOnNhd (fun z => (f z - 1).re) (closedBall 0 1) :=
    fun z hz => ((hf z hz).sub analyticAt_const).harmonicAt_re
  rw [radial_average hr (fun z => (f z - 1).re),hh.circleAverage_poissonKernel_smul hr.ball]

theorem error_integrable (hf : ContinuousOn f (closedBall 0 1)) (hr : band r) :
    Integrable (fun t => radial r t * residual (f (circle t))) angles := by
  refine radial_integrable (u:=fun z => residual (f z)) hr ?_
  exact ContinuousOn.circleIntegrable zero_le_one
    ((residual_continuous.comp_continuousOn hf).mono sphere_subset_closedBall)

theorem offset_integrable (hf : inside f) (hr : band r) :
    Integrable (fun t => radial r t * (f (circle t)-1).re) angles := by
  refine radial_integrable (u:=fun z => (f z - 1).re) hr ?_
  have hh := (AnalyticOnNhd.continuousOn hf).sub (continuousOn_const (c:=(1:ℂ)))
  exact ContinuousOn.circleIntegrable zero_le_one
    ((Complex.continuous_re.comp_continuousOn hh).mono sphere_subset_closedBall)

theorem error_approach (hf : ContinuousOn f (closedBall 0 1)) (hr : band r) :
    approached (dev f) r = ENNReal.ofReal (errorIntegral f r) :=
  approached_integral (g':=fun t => residual (f (circle t))) hr
    (.of_forall fun _ => sq_nonneg _) (error_integrable hf hr)

#print axioms boundary_nonzero
#print axioms real_mean
#print axioms error_approach
end Local
end Phase.Certification.Integrated
