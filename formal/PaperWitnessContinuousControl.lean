import LearnBridgeAveragingFailure
import LearnBridgeContinuousTheorem

/-! The two one-cell averages are distinguishable even by a spin measurement. -/

noncomputable section
namespace QuantumLearning.PaperWitness.ContinuousControl

open Calibration Control Control.Device Control.Counterexample

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def models (b : Bool) : Device 1 := (system 1 b).averaged zero_lt_one 1

theorem separated :
    0 < fullDist 1 (models true) (models false) ∧ 0 < bitDist 1 (models true) (models false) :=
  ⟨(changes_distance zero_lt_one (Operational.full zero_lt_one zero_le_one)).2,
   (changes_distance zero_lt_one (Operational.bit zero_lt_one zero_le_one)).2⟩

def d (i j : Bool) := fullDist 1 (models i) (models j)

theorem covered : Covered d := by
  intro γ h
  refine ⟨Finset.univ, fun x => ⟨x, Finset.mem_univ _, ?_⟩⟩
  rw [d,full_diag zero_lt_one zero_le_one]
  exact h.le

theorem calibration :
    UniformCalibration (protocols.{0,0} Bool) d ∧
      CompactMoments zero_lt_one 1 models ∧
      Calibrates (binary 1 models) d := by
  obtain ⟨hc,hm,hs,hb⟩ := full_control zero_lt_one zero_lt_one models
  have h := hm.mp covered
  exact ⟨hc.mpr covered,h,hb.mp (hs.mp h)⟩

#print axioms separated
#print axioms covered
#print axioms calibration

end QuantumLearning.PaperWitness.ContinuousControl
