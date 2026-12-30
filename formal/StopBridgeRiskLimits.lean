import StopBridgePenalty
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

open Carry
variable (S : Sequence)

theorem declared_limit :
    Tendsto (fun m => declaredPrecision m (S.schedule m)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ S.H_limit
  filter_upwards [stages S] with m h
  exact le_mul_of_one_le_left (S.schedule m).positive.le
    (show (1:ℝ) ≤ attempts m by exact_mod_cast h.n_pos)

theorem precision_limit :
    Tendsto (fun m => precision m (S.schedule m)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (declared_limit S)
  filter_upwards [stages S] with m h
  exact h.precision_le

theorem slack_limit : Tendsto slack atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (10:ℝ)^7)).div_atTop
    ((tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp log_limit)

theorem penalty_limit :
    Tendsto (fun m => penalty m * precision m (S.schedule m)) atTop (𝓝 0) := by
  have hu : Tendsto (fun m : ℕ => 10^20 / Real.log m ^ 8 + π^2 * (5 / (m:ℝ)^2))
      atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (10:ℝ)^20)).div_atTop
      ((tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp log_limit)
    have hv := (tendsto_const_nhds (x := (5:ℝ))).div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa using ht.add (hv.const_mul (π^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [stages S] with m h
    exact mul_nonneg (penalty_nonneg m) (precision_pos h).le
  filter_upwards [stages S] with m h
  exact h.penalty_bound

theorem declared_penalty :
    Tendsto (fun m => penalty m * declaredPrecision m (S.schedule m)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (penalty_limit S) ?_ ?_
  · filter_upwards [stages S] with m h
    exact mul_nonneg (penalty_nonneg m) h.declared_pos.le
  filter_upwards [stages S] with m h
  exact mul_le_mul_of_nonneg_left h.precision_le (penalty_nonneg _)

#print axioms declared_limit
#print axioms precision_limit
#print axioms penalty_limit
#print axioms declared_penalty
end QuantumLearning.StopBridge.Circle
