import ReceiverSkyS2Flat
import ReceiverSkyS2Line
import ReceiverSkyS2Curve
import ReceiverSkyTimeBounds

/-!
# Absolute S2 phase distances for four classes of background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open S2 Drift

def rawS2 := Drift.signal series unitAction
def nuisance (m : Drift.Mask) := Drift.space m series unitAction
def s2Distance (m : Drift.Mask) := Drift.distTo m series unitAction

def sumLo : ℕ := 569115476763711457353152121520285296053076396460418905
def sumHi : ℕ := 569115476763711457353152121520285296053076396460420105

/-- The absolute scale uses the same integer samples as the relative fits. -/
theorem norm_range :
    894062564789476/10^22 < ‖rawS2‖ ∧ ‖rawS2‖ < 894062564789478/10^22 := by
  let s := Drift.run solverFlat series witnessFlat
  have ht : s.ok = true ∧ s.baseLo = sumLo ∧ s.baseHi = sumHi := by
    decide +kernel
  have hr := Drift.run_valid (p:=solverFlat) (by decide +kernel) ht.1
  have he : (sumLo:ℝ) ≤ Drift.base series ∧ Drift.base series ≤ (sumHi:ℝ) := by
    rw [← ht.2.1,← ht.2.2]
    exact ⟨hr.baseLo,hr.baseHi⟩
  rw [rawS2,Drift.init_norm _ unit_pos.le]
  have hl := mul_le_mul_of_nonneg_left he.1 unit_pos.le
  have hu := mul_le_mul_of_nonneg_left he.2 unit_pos.le
  unfold sumLo at hl
  unfold sumHi at hu
  push_cast at hl hu
  exact ⟨by linarith only [hl,unit_bounds.1], by linarith only [hu,unit_bounds.2]⟩

theorem gap_range {m : Drift.Mask} {l h : ℕ} (hb : Drift.Bracket m series l h) :
    Drift.frac l * (894062564789476/10^22) ≤ s2Distance m ∧
    s2Distance m ≤ Drift.frac h * (894062564789478/10^22) := by
  obtain ⟨a,b⟩ := Drift.metric unit_pos hb
  exact ⟨le_trans (mul_le_mul_of_nonneg_left norm_range.1.le
    (by unfold Drift.frac Drift.places; positivity)) a,
    b.trans (mul_le_mul_of_nonneg_left norm_range.2.le
    (by unfold Drift.frac Drift.places; positivity))⟩

theorem s2Free :
    89406256478/10^18 < s2Distance knownOnly ∧ s2Distance knownOnly < 89406256480/10^18 := by
  have hh := gap_range (Drift.known_bracket rangeFlat.1)
  norm_num [Drift.frac,Drift.places] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem s2Flat :
    91027890698/10^20 < s2Distance Drift.offset ∧ s2Distance Drift.offset < 91027890700/10^20 := by
  have hh := gap_range rangeFlat
  norm_num [Drift.frac,Drift.places] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem s2Line :
    60322658865/10^22 < s2Distance Drift.drift ∧ s2Distance Drift.drift < 60322658868/10^22 := by
  have hh := gap_range rangeLine
  norm_num [Drift.frac,Drift.places] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem s2Curve :
    333350203/10^22 < s2Distance S2.quadratic ∧ s2Distance S2.quadratic < 333350205/10^22 := by
  have hh := gap_range rangeCurve
  norm_num [Drift.frac,Drift.places] at hh
  constructor <;> linarith only [hh.1,hh.2]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.norm_range
#print axioms QuantumLearning.Receiver.Decision.Sky.gap_range
#print axioms QuantumLearning.Receiver.Decision.Sky.s2Free
#print axioms QuantumLearning.Receiver.Decision.Sky.s2Flat
#print axioms QuantumLearning.Receiver.Decision.Sky.s2Line
#print axioms QuantumLearning.Receiver.Decision.Sky.s2Curve
