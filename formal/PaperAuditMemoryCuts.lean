import ResetBridgeClockObstruction

/-!
# What is lost if no qubit can enter the next call?
-/

noncomputable section
namespace QuantumLearning.Reset.Precision.Clock

open Matrix _root_.Phase _root_.Phase.Metrology QuantumLearning.GuardedPhase
open _root_.Phase.UnitaryMemory QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

/-- A fresh input on every call. The isolated archive may still be measured. -/
def singles (m : ℕ) : Set (List ℕ) := {List.replicate m 1}

theorem singles_schedule (m : ℕ) : Schedules m (singles m) := by
  refine ⟨Set.singleton_nonempty _, ?_, ?_⟩
  · rintro l (rfl : l = List.replicate m 1)
    simp [List.sum_replicate]
  · rintro l (rfl : l = List.replicate m 1) i hi
    exact (List.eq_of_mem_replicate hi) ▸ Nat.zero_lt_one

theorem singles_weight (m : ℕ) : weight (singles m) = m := by
  simp [singles, weight, best, Declared.cost, duration, List.sum_replicate]

theorem information_cut (m : ℕ) :
    optimum channelSpace X (singles m) 1 = m ∧
      jAll channelSpace m (X 0) (D 0) = (m : ℝ) ^ 2 := by
  rw [schedule_exact (singles_schedule m),singles_weight,all_exact]
  exact ⟨rfl,rfl⟩

theorem contrast_cut (m : ℕ) (hm : 0 < m) :
    archiveValue channelSpace (singles m) (X 0) (X (Real.pi/m)) ≤
      Real.pi / (2 * Real.sqrt m) ∧
    phaseGap m (X 0) (X (Real.pi/m)) branch = 1 := by
  have h : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  constructor
  · have hb := archive_bound (singles_schedule m) hm (Real.pi/m)
    rw [singles_weight,abs_of_pos (by positivity)] at hb
    apply hb.trans_eq
    field_simp
    nlinarith only [Real.sq_sqrt h.le]
  · rw [power_gap, mul_div_cancel₀ _ h.ne',Real.sin_pi_div_two,abs_one]

#print axioms singles_schedule
#print axioms singles_weight
#print axioms information_cut
#print axioms contrast_cut
end QuantumLearning.Reset.Precision.Clock
