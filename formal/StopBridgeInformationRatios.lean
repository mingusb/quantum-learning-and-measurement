import StopBridgeRiskLimits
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

theorem pilot_price :
    Tendsto (fun m : ℕ => (singles m:ℝ) / declaredPrecision m (S.schedule m)) atTop (𝓝 0) := by
  have hu := (tendsto_const_nhds (x := (5:ℝ))).div_atTop S.H_limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [stages S] with m h
    exact div_nonneg (Nat.cast_nonneg _) h.declared_pos.le
  filter_upwards [stages S] with m h
  have hh := (S.schedule m).positive
  have hn := h.declared_pos
  have hl : (singles m : ℝ) ≤ m := by
    exact_mod_cast h.enough.trans (show spare m (S.schedule m) ≤ m from Nat.sub_le _ _)
  rw [div_le_div_iff₀ hn hh,declaredPrecision,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hl.trans (attempts_lower h.large)) hh.le

theorem rest_ratio :
    Tendsto (fun m : ℕ => ((W m (S.schedule m) : ℝ) - singles m) /
      declaredPrecision m (S.schedule m)) atTop (𝓝 1) := by
  have hh := S.ratio.sub (pilot_price S)
  simpa only [sub_zero,declaredPrecision,sub_div] using hh

theorem declared_ratio :
    Tendsto (fun m : ℕ => (1 + (W m (S.schedule m) : ℝ)) /
      declaredPrecision m (S.schedule m)) atTop (𝓝 1) := by
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (declared_limit S)).add S.ratio
  simpa only [zero_add,declaredPrecision,add_div] using hh

theorem growth_ratio :
    Tendsto (fun m : ℕ => (1 + Real.log m / 4) / (S.schedule m).H) atTop (𝓝 1) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).div_atTop S.H_limit
  have hu := (tendsto_const_nhds (x := (1:ℝ)/4)).div S.asymptotic (by norm_num)
  have hv := hh.add hu
  rw [zero_add,div_self (by norm_num : (1:ℝ)/4 ≠ 0)] at hv
  refine hv.congr' ?_
  filter_upwards [stages S] with m h
  have hp := h.log_pos
  have ht := (S.schedule m).positive
  simp only [Pi.div_apply]
  field_simp

theorem stopped_ratio :
    Tendsto (fun m : ℕ => (1 + (1 + Real.log m / 4) * W m (S.schedule m)) /
      precision m (S.schedule m)) atTop (𝓝 1) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (precision_limit S)
  have hv := hh.add ((growth_ratio S).mul S.ratio)
  rw [zero_add,one_mul] at hv
  refine hv.congr' ?_
  filter_upwards [stages S] with m h
  rw [precision_eq,declaredPrecision,div_mul_div_comm,mul_comm (S.schedule m).H,← add_div]

#print axioms pilot_price
#print axioms rest_ratio
#print axioms declared_ratio
#print axioms growth_ratio
#print axioms stopped_ratio
end QuantumLearning.StopBridge.Circle
