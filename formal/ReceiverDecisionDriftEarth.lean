import ReceiverDecisionDriftTable
import ReceiverDecisionSignEarth

/-!
# The phase available when every foreground column is fitted
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def recordLo : ℕ := 324465973718708005873165118832
def recordHi : ℕ := 324465973718708005873165120032

theorem reference_bound :
    (recordLo:ℝ) ≤ base fine ∧ base fine ≤ (recordHi:ℝ) := by
  let s := run fitOffset400 fine testsOffset400
  have ht : s.ok = true ∧ s.baseLo = recordLo ∧ s.baseHi = recordHi := by
    decide +kernel
  have hr := run_valid (p := fitOffset400) (by decide +kernel) ht.1
  rw [← ht.2.1,← ht.2.2]
  exact ⟨hr.baseLo,hr.baseHi⟩

def finput := signal fine unitAction
def full := space curvature fine unitAction

theorem record_norm :
    509725868464310834/10^49 < ‖finput‖ ∧ ‖finput‖ < 509725868464310836/10^49 := by
  rw [finput,init_norm _ unit_pos.le]
  obtain ⟨a,b⟩ := reference_bound
  have hx := mul_le_mul_of_nonneg_left a unit_pos.le
  have hy := mul_le_mul_of_nonneg_left b unit_pos.le
  unfold recordLo at hx
  unfold recordHi at hy
  push_cast at hx hy
  exact ⟨by linarith only [hx,unit_bounds.1],by linarith only [hy,unit_bounds.2]⟩

theorem full_phase :
    377686316/10^47 < Metric.infDist finput (full : Set _) ∧
    Metric.infDist finput (full : Set _) < 377686327/10^47 := by
  obtain ⟨a,b⟩ := metric unit_pos bracketCurvature400
  change frac _ * ‖finput‖ ≤ Metric.infDist finput (full : Set _) at a
  change Metric.infDist finput (full : Set _) ≤ frac _ * ‖finput‖ at b
  unfold frac places at a b
  push_cast at a b
  exact ⟨by linarith only [a,record_norm.1],by linarith only [b,record_norm.2]⟩

end QuantumLearning.Receiver.Decision.Drift

#print axioms QuantumLearning.Receiver.Decision.Drift.reference_bound
#print axioms QuantumLearning.Receiver.Decision.Drift.record_norm
#print axioms QuantumLearning.Receiver.Decision.Drift.full_phase

