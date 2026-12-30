import ReceiverLimitTime

/-!
# Two exact scalar ceilings for the proposed waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

set_option maxHeartbeats 7500000

def top : ℝ := (19374323087629/10^16)^2
def ceilingSignal (δ : ℝ) := top + δ/1200*(rows.map extra).sum
def floorNoise := (rows.map portion).sum

structure CeilingTest (δ γ : ℝ) : Prop where
  eps : 0 ≤ δ
  fee : 0 < γ
  one : 0 < singleBound Nsig signedPower δ
  strict : ceilingSignal δ ^ 2 < γ * (singleBound Nsig signedPower δ)^2 * floorNoise

theorem noise_floor_pos : 0 < floorNoise := by
  norm_num [floorNoise,rows,portion,Row.lower,visibility,limit]

theorem fine_ceiling : CeilingTest (1/10000) (466949/100000) := by
  constructor <;>
    norm_num [ceilingSignal,top,rows,extra,count,toll,Row.left,Row.right,Row.lower,Row.upper,
      visibility,floorNoise,portion,limit,singleBound,Nsig,signedPower,benchmark,axisScale,
      unitScale,highScale]

theorem wide_ceiling : CeilingTest (1/1000) (40815/10000) := by
  constructor <;>
    norm_num [ceilingSignal,top,rows,extra,count,toll,Row.left,Row.right,Row.lower,Row.upper,
      visibility,floorNoise,portion,limit,singleBound,Nsig,signedPower,benchmark,axisScale,
      unitScale,highScale]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.noise_floor_pos
#print axioms QuantumLearning.Receiver.Robust.fine_ceiling
#print axioms QuantumLearning.Receiver.Robust.wide_ceiling

