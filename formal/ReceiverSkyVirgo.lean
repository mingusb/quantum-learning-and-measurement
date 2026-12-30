import ReceiverSkyPointTide

/-!
# A projected tide for a specified Virgo point approximation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- These are adopted central values, conditional inputs to the model. -/
def virgoMass : ℝ := 63 * 10^13
def virgoDistance : ℝ := 16.5 * metreMpc
def virgo : ℂ := source virgoMass virgoDistance 1

theorem parsec_interval : 30856775814913672 < metrePC ∧ metrePC < 30856775814913674 := by
  unfold metrePC metreAU
  rw [lt_div_iff₀ Real.pi_pos,div_lt_iff₀ Real.pi_pos]
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

theorem virgo_distance : 5091368009460755*10^8 < virgoDistance ∧
    virgoDistance < 5091368009460757*10^8 := by
  unfold virgoDistance metreMpc
  constructor <;> linarith only [parsec_interval.1,parsec_interval.2]

theorem virgo_strength :
    9502545862990 / 10^49 < ‖virgo‖ ∧ ‖virgo‖ < 9502545862991 / 10^49 := by
  have hd : 0 < virgoDistance := lt_trans (by norm_num) virgo_distance.1
  have hl := pow_lt_pow_left₀ virgo_distance.1 (by norm_num) (by decide : (3:ℕ) ≠ 0)
  have hu := pow_lt_pow_left₀ virgo_distance.2 hd.le (by decide : (3:ℕ) ≠ 0)
  rw [virgo,source_norm (by norm_num [virgoMass]) hd,norm_one,one_pow,mul_one,
    favorable,strength,← mul_div_assoc,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  unfold gmSun virgoMass
  exact ⟨by linarith only [hu],by linarith only [hl]⟩

theorem virgo_size :
    9502545862990 / 10^39 < (100000:ℝ)^2*‖virgo‖ ∧
    (100000:ℝ)^2*‖virgo‖ < 9502545862991 / 10^39 := by
  constructor <;> linarith only [virgo_strength.1,virgo_strength.2]

theorem virgo_small : (100000:ℝ)^2*‖virgo‖ ≤ 1/1000 :=
  virgo_size.2.le.trans (by norm_num)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.parsec_interval
#print axioms QuantumLearning.Receiver.Decision.Sky.virgo_distance
#print axioms QuantumLearning.Receiver.Decision.Sky.virgo_strength
#print axioms QuantumLearning.Receiver.Decision.Sky.virgo_size
#print axioms QuantumLearning.Receiver.Decision.Sky.virgo_small
