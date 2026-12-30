import ReceiverDecisionCircleScales

/-!
# A pair of equal pulse weights at each offset from the midpoint
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

abbrev Tick := Fin 100 × Fin 3
abbrev Times := Tick × Bool

def delay (i : Tick) : ℕ := 250*(2*i.1.val+i.2.val)
def mult (i : Tick) : ℕ := if i.2.val = 1 then 4 else 1
def duration (i : Tick) : ℝ := 500/6 * mult i
def weight (i : Tick) : ℝ := base * mult i
def turn (i : Tick) : ℝ := 2*rate * delay i
def sampleTime (k : Times) : ℝ := if k.2 then 50000 + (delay k.1:ℝ) else 50000 - delay k.1

theorem delay_le (i : Tick) : delay i ≤ 50000 := by
  unfold delay
  omega

theorem time_bounds (k : Times) : 0 ≤ sampleTime k ∧ sampleTime k ≤ 100000 := by
  have h : (delay k.1:ℝ) ≤ 50000 := by exact_mod_cast delay_le k.1
  unfold sampleTime
  split <;> constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) (delay k.1)]

theorem weight_pos (i : Tick) : 0 < weight i := by
  exact mul_pos base_positive (Nat.cast_pos.mpr (by unfold mult; split <;> decide))

theorem turn_bounds (i : Tick) : 0 ≤ turn i ∧ turn i ≤ swing := by
  have hr : 0 ≤ rate := le_trans (by norm_num) solar_frequency.1
  have h : (delay i:ℝ) ≤ 50000 := by exact_mod_cast delay_le i
  unfold turn swing
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left h hr]⟩

theorem count_all : (∑ i : Tick, mult i) = 600 := by decide +kernel
theorem count_one : (∑ i : Tick, mult i * delay i) = 15000000 := by decide +kernel
theorem count_three :
    (∑ i : Tick, mult i * (delay i)^3) = 18750000000000000 := by decide +kernel

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.delay_le
#print axioms QuantumLearning.Receiver.Decision.time_bounds
#print axioms QuantumLearning.Receiver.Decision.weight_pos
#print axioms QuantumLearning.Receiver.Decision.turn_bounds
#print axioms QuantumLearning.Receiver.Decision.count_all
#print axioms QuantumLearning.Receiver.Decision.count_one
#print axioms QuantumLearning.Receiver.Decision.count_three

