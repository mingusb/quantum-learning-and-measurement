import LearnBridgeRateConstant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithmic error has zero right limit
-/

open Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

variable {n k : ℕ} {a T D δ : ℝ}

theorem rate_limit_zero (C : ℝ) (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ => C^n * L x ^ 2 * x^(1/(n : ℝ))) (𝓝[>] 0) (𝓝 0) := by
  let r := 1 / (n : ℝ) / 2
  have hr : 0 < r := by unfold r; positivity
  have ht : Tendsto (fun x : ℝ => x^r) (𝓝[>] 0) (𝓝 0) := by
    have hh := (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).rpow_const (Or.inr hr.le)
    rw [Real.zero_rpow hr.ne'] at hh
    exact tendsto_nhdsWithin_of_tendsto_nhds hh
  have h := (tendsto_const_nhds (x := C^n)).mul
    ((ht.sub (tendsto_log_mul_rpow_nhdsGT_zero hr)).pow 2)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have he : x^(1/(n : ℝ)) = x^r*x^r := by
    rw [← Real.rpow_add hx', show r+r = 1/(n : ℝ) by unfold r; ring]
  rw [L_eq hx', he]
  ring

theorem rate_force_zero (C : ℝ) (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → r ≤ C^n * L δ^2 * δ^(1/(n : ℝ))) :
    r = 0 := by
  refine le_antisymm (ge_of_tendsto (rate_limit_zero C hn) ?_) hr
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx hx'
  exact h x hx (le_of_lt hx')

#print axioms rate_limit_zero
#print axioms rate_force_zero

end QuantumLearning.Control
