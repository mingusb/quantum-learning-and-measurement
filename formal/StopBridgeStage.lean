import StopBridgePilot
import StopBridgeInventory
import ResetBridgeInventoryLimit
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


def sampleCount (m : ℕ) := ⌈(m:ℝ)/(2*Real.log m ^ 3)⌉₊
def singles (m : ℕ) := 2 * sampleCount m
def tolerance (m : ℕ) := 16 * Real.log m ^ 2 / Real.sqrt m
def radius (m : ℕ) := 8 * tolerance m
def pilotCost (m : ℕ) := 4 / (m:ℝ)^4

structure Stage (m : ℕ) (s : Schedule) : Prop where
  estimates : Estimates m s
  large : 20 ≤ m
  logs : 100 ≤ Real.log m
  low : Real.log m / 8 ≤ s.H
  high : s.H ≤ Real.log m

theorem stages (S : Sequence) : ∀ᶠ m in atTop, Stage m (S.schedule m) := by
  filter_upwards [S.estimates,eventually_ge_atTop 20,log_limit.eventually_ge_atTop 100,
    S.asymptotic.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/8 < 1/4)),
    S.asymptotic.eventually (gt_mem_nhds (by norm_num : (1:ℝ)/4 < 1))]
    with m hs hm hl hd hu
  have hp : 0 < Real.log m := by linarith
  refine ⟨hs,hm,hl,?_,?_⟩
  · have hh := (lt_div_iff₀ hp).mp (show 1 / 8 < (S.schedule m).H / Real.log m from hd)
    linarith
  have hh := (div_lt_iff₀ hp).mp (show (S.schedule m).H / Real.log m < 1 from hu)
  linarith

namespace Stage
variable (h : Stage m s)
include h

theorem pos : 0 < m := lt_of_lt_of_le (by decide) h.large
theorem real_pos : (0:ℝ) < m := Nat.cast_pos.mpr h.pos
theorem log_pos : 0 < Real.log m := lt_of_lt_of_le (by norm_num) h.logs
theorem L_pos : 0 < length m := h.estimates.length_pos
theorem n_pos : 0 < attempts m := by have := h.large; unfold attempts; omega
theorem H_ge : 1 ≤ s.H := by linarith [h.logs,h.low]

theorem width_bound : length m * Real.log m ^ 6 ≤ Real.sqrt m := by
  have hp := h.log_pos
  exact (le_div_iff₀ (by positivity : 0 < Real.log m ^ 6)).mp (Nat.floor_le (by positivity))

theorem sqrt_bound : Real.log m ^ 6 ≤ Real.sqrt m := by
  have hl : (1:ℝ) ≤ length m := by exact_mod_cast h.L_pos
  exact (le_mul_of_one_le_left (by positivity) hl).trans h.width_bound

theorem sample : 0 < sampleCount m := by
  have := h.log_pos
  have := h.real_pos
  exact Nat.ceil_pos.mpr (by positivity)

theorem enough : singles m ≤ spare m s := by
  have hm : (20:ℝ) ≤ m := by exact_mod_cast h.large
  have hl : 10 ≤ Real.log m := by linarith [h.logs]
  have hh := pow_le_pow_left₀ (by norm_num) hl 3
  have hp := h.log_pos
  have hz := h.real_pos
  have ht : (m:ℝ)/(2*Real.log m ^ 3) ≤ (m:ℝ)/20 := by
    exact div_le_div_of_nonneg_left hz.le (by norm_num) (by linarith)
  have hn : (sampleCount m:ℝ) ≤ (m:ℝ)/(2*Real.log m ^ 3) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hv : (m:ℝ) ≤ 3 * spare m s := by exact_mod_cast (h.estimates.filler hl).2
  have hh' : 2 * (sampleCount m:ℝ) ≤ spare m s := by linarith
  exact_mod_cast hh'

#print axioms width_bound
#print axioms enough
end Stage
#print axioms stages
end QuantumLearning.StopBridge.Circle
