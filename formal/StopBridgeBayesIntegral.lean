import StopBridgePeriodic
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}


def average (f : ℝ → ℝ) := (∫ t in (0:ℝ)..2*π, f t) / (2*π)
def bayes (P : Ω → ℝ → ℝ) (g : Ω → ℝ) := average (risk chord P g)
abbrev Integrates (f : ℝ → ℝ) := IntervalIntegrable f volume 0 (2*π)

variable {u w : ℝ → ℝ}

@[simp] theorem average_const (x : ℝ) : average (fun _ => x) = x := by
  rw [average,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact mul_div_cancel_left₀ _ Real.two_pi_pos.ne'

theorem average_mono (hu : Integrates u) (hw : Integrates w) (h : ∀ x, u x ≤ w x) :
    average u ≤ average w :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on Real.two_pi_pos.le hu hw
    (fun t _ => h t)) Real.two_pi_pos.le

theorem average_add (hu : Integrates u) (hw : Integrates w) :
    average (fun x => u x + w x) = average u + average w := by
  rw [average,intervalIntegral.integral_add hu hw,add_div]
  rfl

theorem average_sub (hu : Integrates u) (hw : Integrates w) :
    average (fun x => u x - w x) = average u - average w := by
  rw [average,intervalIntegral.integral_sub hu hw,sub_div]
  rfl

theorem average_mul (c : ℝ) (u : ℝ → ℝ) : average (fun x => c * u x) = c * average u := by
  rw [average,intervalIntegral.integral_const_mul,mul_div_assoc]
  rfl

theorem average_div (c : ℝ) (u : ℝ → ℝ) : average (fun x => u x / c) = average u / c := by
  rw [average,intervalIntegral.integral_div,div_right_comm]
  rfl

namespace Model

theorem cross_integrates (h : Model P J) (g : Ω → ℝ) : Integrates (cross P g) := by
  have hm : Measurable (cross P g) := by
    unfold cross
    apply Finset.measurable_fun_sum
    exact fun i _ => (Real.continuous_sin.comp
      (continuous_const.sub continuous_id')).measurable.mul (measurable_deriv _)
  have hc : Integrates (fun _ => Real.sqrt (J * π^2)) := intervalIntegrable_const
  refine hc.mono_fun hm.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
  dsimp only
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.abs_le_sqrt ((h.score_sq g θ).trans (mul_le_mul_of_nonneg_left
    (h.risk_sandwich chord_loss g θ).2.2 h.bound_nonneg))

theorem identity (h : Model P J) (g : Ω → ℝ) :
    average (cross P g) = 1 - bayes P g / 2 := by
  have hc := h.cross_integrates g
  have hr : Integrates (risk chord P g) := (h.risk_continuous g).intervalIntegrable _ _
  have ht := hc.sub (intervalIntegrable_const (c := (1:ℝ)))
  have he : average (fun t => cross P g t - 1 + risk chord P g t / 2) = 0 := by
    rw [average,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.bias_deriv g t)
      (ht.add (hr.div_const _))]
    have hp := h.bias_periodic g 0
    rw [zero_add] at hp
    rw [hp,sub_self,zero_div]
  rw [average_add ht (hr.div_const _),average_sub hc intervalIntegrable_const,
    average_const,average_div] at he
  rw [bayes]
  linarith

#print axioms cross_integrates
#print axioms identity
end Model
end QuantumLearning.StopBridge.Circle
