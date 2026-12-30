import StopBridgeHardPrice
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

open Asymptotics Filter

theorem all_lower (h : Budget.Large m) : center m - 130 ≤ rhoAll m := by
  obtain ⟨t,ht⟩ := Budget.available m (Budget.allowance m)
  exact (Budget.hard_lower h ht).trans ((all_max m).2 ⟨t,ht.whole,rfl⟩)

theorem all_sharp (h : Budget.Large m) : |rhoAll m - center m| ≤ 130 :=
  abs_le.mpr ⟨by linarith [all_lower h],by linarith [all_upper h.positive h.log_one]⟩

theorem eventually_large : ∀ᶠ m : ℕ in atTop, Budget.Large m :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 128

theorem all_asymptotic :
    (fun m : ℕ => rhoAll m - (Real.log m + Real.log (Real.log m)) / 4) =O[atTop]
      (fun _ => (1:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 130
  filter_upwards [eventually_large] with m hm
  simpa only [Real.norm_eq_abs,abs_one,mul_one,center] using all_sharp hm

theorem additional_gain (h : Budget.Large m) :
    |(rhoAll m - rho m) - Real.log (Real.log m) / 4| ≤ 275/2 := by
  have hh := abs_le.mp (all_sharp h)
  have hs := abs_le.mp (fixed_sharp (show 2 ≤ m from le_trans (by decide) h.size))
  unfold center at hh
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem additional_asymptotic :
    (fun m : ℕ => (rhoAll m - rho m) - Real.log (Real.log m) / 4) =O[atTop]
      (fun _ => (1:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (275/2)
  filter_upwards [eventually_large] with m hm
  simpa only [Real.norm_eq_abs,abs_one,mul_one] using additional_gain hm

#print axioms all_lower
#print axioms all_sharp
#print axioms all_asymptotic
#print axioms additional_asymptotic
end QuantumLearning.StopBridge.Prices
