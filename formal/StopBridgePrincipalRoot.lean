import StopBridgeDiskEstimate
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.AbsMax
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

theorem root_square (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Complex.sqrt,Complex.cpow_def_of_ne_zero hz,pow_two,← Complex.exp_add,
    show Complex.log z * 2⁻¹ + Complex.log z * 2⁻¹ = Complex.log z by ring,Complex.exp_log hz]

theorem root_re (z : ℂ) : 0 ≤ (Complex.sqrt z).re := by
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simp <;> positivity

theorem root_unique (h : w^2 = z) (hw : 0 < w.re ∨ w = 0) : Complex.sqrt z = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((root_square z).trans h.symm) with he | he
  · exact he
  rcases hw with hp | hp
  · have hh := root_re z
    rw [he,Complex.neg_re] at hh
    linarith
  rw [he,hp,neg_zero]

def radical (z : ℂ) := 2 * (1 + z^2)
def denominator (z : ℂ) := 1 + z + Complex.sqrt (radical z)
def halfMap (z : ℂ) := 8 * Complex.I * (1-z) / denominator z

theorem denominator_ne (z : ℂ) : denominator z ≠ 0 := by
  intro he
  unfold denominator at he
  have hh := root_square (radical z)
  rw [eq_neg_of_add_eq_zero_right he,radical] at hh
  have ha : (z-1)^2 = 0 := by linear_combination -hh
  have hz := sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
  have hp := root_re (radical z)
  rw [eq_neg_of_add_eq_zero_right he,hz,Complex.neg_re,Complex.add_re,Complex.one_re] at hp
  linarith

theorem radical_re (z : ℂ) : (radical z).re = 2 * (1 + (z^2).re) := by
  simp [radical]

theorem radical_nonneg (hz : z ∈ closedBall (0:ℂ) 1) : 0 ≤ (radical z).re := by
  rw [mem_closedBall,dist_zero_right] at hz
  have hh := (abs_le.mp (Complex.abs_re_le_norm (z^2))).1
  rw [norm_pow] at hh
  rw [radical_re]
  linarith only [hh,pow_le_one₀ (norm_nonneg _) hz (n:=2)]

theorem radical_pos (hz : z ∈ ball (0:ℂ) 1) : 0 < (radical z).re := by
  rw [mem_ball,dist_zero_right] at hz
  have hh := (abs_le.mp (Complex.abs_re_le_norm (z^2))).1
  rw [norm_pow] at hh
  rw [radical_re]
  nlinarith only [hh,hz,norm_nonneg z]

theorem halfMap_continuous (hz : z ∈ closedBall (0:ℂ) 1) : ContinuousAt halfMap z := by
  have hh : ContinuousAt (fun v => Complex.sqrt (radical v)) z :=
    (Complex.continuousAt_sqrt (Or.inl (radical_nonneg hz))).comp
      (show ContinuousAt radical z by unfold radical;fun_prop)
  exact ContinuousAt.div (f:=fun v => 8 * Complex.I * (1-v))
    (by fun_prop) ((continuousAt_const.add continuousAt_id).add hh) (denominator_ne z)

theorem halfMap_smooth (hz : 0 < (radical z).re) : DifferentiableAt ℂ halfMap z := by
  have hh : DifferentiableAt ℂ (fun v => Complex.sqrt (radical v)) z :=
    (Complex.differentiableAt_sqrt (Or.inl hz)).comp _
      (show DifferentiableAt ℂ radical z by unfold radical;fun_prop)
  exact DifferentiableAt.div (c:=fun v => 8 * Complex.I * (1-v))
    (by fun_prop) ((differentiableAt_const _).add differentiableAt_id |>.add hh) (denominator_ne z)

theorem halfMap_analytic : AnalyticOnNhd ℂ halfMap (ball 0 1) :=
  DifferentiableOn.analyticOnNhd (fun _ hz =>
    (halfMap_smooth (radical_pos hz)).differentiableWithinAt) isOpen_ball

theorem halfMap_anchor : halfMap 1 = 0 := by simp [halfMap]

#print axioms halfMap_analytic
#print axioms root_unique
#print axioms denominator_ne
#print axioms radical_nonneg
#print axioms radical_pos
end Local
end Phase.Certification.Integrated
