import StopBridgeSupply

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory
open StopTail


variable {m : ℕ} {s : Schedule}

theorem Estimates.W_estimate (h : Estimates m s) (hl : 10 ≤ Real.log m) :
    (attempts m : ℝ) * s.H ≤ (W m s : ℝ) ∧
      (W m s : ℝ) ≤ (1 + 1 / Real.log m) * attempts m * s.H + 2 * m := by
  let count := ∑ j ∈ range s.R, (reserve m s j : ℝ) * (s.grid.b (j+1) : ℝ)^2
  have he : (W m s : ℝ) = count + spare m s := by
    unfold W count
    push_cast
    rfl
  have hp : 0 < Real.log m := by linarith
  have hb : count ≤ (1 + 1 / Real.log m) * attempts m * s.H + (m : ℝ) / 10 := by
    rw [← s.moment]
    exact h.reserved_bound hl (fun j => (s.grid.b (j+1) : ℝ)^2)
      fun j hj => ⟨sq_nonneg _,(h.width_bounds j hj).2⟩
  have hd : (attempts m : ℝ) * s.H ≤ count := by
    rw [← s.moment,Grid.second,Finset.mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hn : (attempts m : ℝ) ≤ (1 + 1 / Real.log m) * attempts m := by
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    have hu := (mul_le_mul_of_nonneg_right hn (s.law.nonneg j (mem_range.mp hj))).trans
      (reserve_lower m s j)
    rw [mul_comm ((s.grid.b (j+1) : ℝ)^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  rw [he]
  have hh : (spare m s : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
  exact ⟨hd.trans (le_add_of_nonneg_right (by positivity)), by linarith⟩

theorem Sequence.H_limit (S : Sequence) :
    Tendsto (fun m => (S.schedule m).H) atTop atTop := by
  have hh := S.asymptotic.pos_mul_atTop (by norm_num) log_limit
  refine hh.congr' ?_
  filter_upwards [log_limit.eventually (eventually_gt_atTop 0)] with m hm
  exact div_mul_cancel₀ _ (ne_of_gt hm)

theorem Sequence.ratio (S : Sequence) :
    Tendsto (fun m => (W m (S.schedule m) : ℝ) /
      ((attempts m : ℝ) * (S.schedule m).H)) atTop (𝓝 1) := by
  have hu : Tendsto (fun m : ℕ => 1 + 1 / Real.log m + 10 / (S.schedule m).H)
      atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop log_limit)
    simpa using ht.add ((tendsto_const_nhds (x := (10 : ℝ))).div_atTop S.H_limit)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [S.estimates,eventually_ge_atTop 20,log_limit.eventually_ge_atTop 10]
      with m h hm hl
    have hn : 0 < attempts m := by unfold attempts; omega
    rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn) (S.schedule m).positive),one_mul]
    exact (h.W_estimate hl).1
  · filter_upwards [S.estimates,eventually_ge_atTop 20,log_limit.eventually_ge_atTop 10]
      with m h hm hl
    have hn : 0 < attempts m := by unfold attempts; omega
    have hh := (S.schedule m).positive
    rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hh)]
    refine (h.W_estimate hl).2.trans ?_
    rw [add_mul _ (10 / _), ← mul_assoc (1 + _), mul_left_comm (10 / _), div_mul_cancel₀ _ hh.ne']
    linarith only [attempts_lower hm]

#print axioms Estimates.W_estimate
#print axioms Sequence.H_limit
#print axioms Sequence.ratio
end QuantumLearning.ResetInventory
