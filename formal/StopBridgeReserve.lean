import ResetBridgeInventory
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory
open StopTail


def reserve (m : ℕ) (s : Schedule) (j : ℕ) : ℕ :=
  ⌈(1 + 1 / Real.log m) * attempts m * s.q j⌉₊

def occupied (m : ℕ) (s : Schedule) := ∑ j ∈ range s.R, reserve m s j * s.grid.b (j + 1)
def spare (m : ℕ) (s : Schedule) := m - occupied m s

def W (m : ℕ) (s : Schedule) :=
  (∑ j ∈ range s.R, reserve m s j * s.grid.b (j + 1)^2) + spare m s

def Schedule.pLast (s : Schedule) := s.q (s.R - 1)

theorem log_limit : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem attempts_upper (m : ℕ) : 4 * (attempts m : ℝ) ≤ m := by
  exact_mod_cast (show 4 * attempts m ≤ m by unfold attempts; omega)

theorem attempts_lower {m : ℕ} (hm : 20 ≤ m) : (m : ℝ) ≤ 5 * attempts m := by
  exact_mod_cast (show m ≤ 5 * attempts m by unfold attempts; omega)

theorem Schedule.endpoint_le (s : Schedule) {j : ℕ} (hj : j < s.R) :
    s.grid.b (j + 1) ≤ s.grid.b s.R := by
  have he : ∀ k, k ≤ s.R → j + 1 ≤ k → s.grid.b (j + 1) ≤ s.grid.b k := by
    intro k hk h
    induction k with
    | zero => omega
    | succ k ih =>
      rcases h.eq_or_lt with hh | hh
      · rw [hh]
      exact (ih (by omega) (by omega)).trans (s.grid.step k hk).le
  exact he _ le_rfl hj

variable {m : ℕ} {s : Schedule}

theorem Estimates.length_pos (h : Estimates m s) : 0 < length m := by
  rw [← h.last]
  exact lt_of_lt_of_le (by rw [s.first]; decide) (s.endpoint_le (j := 0) s.law.pos)

theorem length_sq (hm : 0 < Real.log m) :
    (length m : ℝ)^2 * (Real.log m)^12 ≤ m := by
  have h := Nat.floor_le (show 0 ≤ Real.sqrt m / (Real.log m)^6 by positivity)
  have ha := (le_div_iff₀ (by positivity : 0 < (Real.log m)^6)).mp h
  have hh := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow, ← pow_mul, Real.sq_sqrt (by positivity)] at hh
  exact hh

theorem Estimates.minimum_count (h : Estimates m s) (hm : 20 ≤ m)
    (hl : 0 < Real.log m) (j : ℕ) (hj : j < s.R) :
    (Real.log m)^11 / 80 ≤ (attempts m : ℝ) * s.q j := by
  have hp : 0 < (length m : ℝ) := by exact_mod_cast h.length_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.lower j hj) (Nat.cast_nonneg _))
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  have he := (length_sq hl).trans (attempts_lower hm)
  linarith only [he]

theorem Sequence.uniform_count (S : Sequence) :
    ∀ᶠ m in atTop, ∀ j < (S.schedule m).R,
      (Real.log m)^11 / 80 ≤ (attempts m : ℝ) * (S.schedule m).q j := by
  filter_upwards [S.estimates,eventually_ge_atTop 20,log_limit.eventually (eventually_gt_atTop 0)]
    with m h hm hl
  exact h.minimum_count hm hl

theorem Sequence.growth (S : Sequence) :
    Tendsto (fun m => (attempts m : ℝ) * (S.schedule m).pLast) atTop atTop := by
  have hh : Tendsto (fun m : ℕ => (Real.log m)^11 / 80) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact Tendsto.atTop_mul_const (by norm_num)
      ((tendsto_pow_atTop (by decide : (11 : ℕ) ≠ 0)).comp log_limit)
  refine tendsto_atTop_mono' _ ?_ hh
  filter_upwards [S.uniform_count] with m hm
  exact hm _ (Nat.sub_lt (S.schedule m).law.pos (by decide))

#print axioms Estimates.minimum_count
#print axioms Sequence.uniform_count
#print axioms Sequence.growth
end QuantumLearning.ResetInventory
