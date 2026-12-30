import ReceiverDecisionCircleProjection

/-!
# Solar strength, angular scale and pulse weights for the circular model
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

def amplitude := (solar 0 0).strength
def base := unitAction * 10^70 * amplitude
def swing := rate*100000
def leading := base * (60000000 * rate)

theorem solar_frequency : 19909867014/10^17 ≤ rate ∧ rate ≤ 19909867016/10^17 := by
  rw [rate,Real.le_sqrt (by norm_num) (by norm_num [solarGM,emGM,au]),Real.sqrt_le_iff]
  norm_num [solarGM,emGM,au]

theorem amplitude_limits :
    2777324470/10^53 ≤ amplitude ∧ amplitude ≤ 2777324471/10^53 := by
  have he : rate^4 = ((solarGM+emGM)/au^3)^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,rate,Real.sq_sqrt (by norm_num [solarGM,emGM,au])]
  have hx : amplitude = 4*coupling*au^2*rate^4 := rfl
  rw [hx,he]
  norm_num [coupling,solarGM,emGM,au,distance,light]

theorem base_range : 436308963/10^43 ≤ base ∧ base ≤ 436308965/10^43 := by
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right unit_bounds.1.le
    (by norm_num : (0:ℝ) ≤ 10^70)) amplitude_limits.1
    (by norm_num) (mul_nonneg unit_pos.le (by norm_num))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_right unit_bounds.2.le
    (by norm_num : (0:ℝ) ≤ 10^70)) amplitude_limits.2
    (le_trans (by norm_num) amplitude_limits.1) (by norm_num)
  unfold base
  exact ⟨by linarith only [h1],by linarith only [h2]⟩

theorem base_positive : 0 < base := lt_of_lt_of_le (by norm_num) base_range.1

theorem swing_range : 0 ≤ swing ∧ swing ≤ 199099/10^7 := by
  unfold swing
  exact ⟨by linarith only [solar_frequency.1],by linarith only [solar_frequency.2]⟩

theorem leading_range : 52121120/10^41 ≤ leading ∧ leading ≤ 52121122/10^41 := by
  have h1 := mul_le_mul base_range.1 solar_frequency.1 (by norm_num) base_positive.le
  have h2 := mul_le_mul base_range.2 solar_frequency.2
    (le_trans (by norm_num) solar_frequency.1) (by norm_num)
  unfold leading
  exact ⟨by linarith only [h1],by linarith only [h2]⟩

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.solar_frequency
#print axioms QuantumLearning.Receiver.Decision.amplitude_limits
#print axioms QuantumLearning.Receiver.Decision.base_range
#print axioms QuantumLearning.Receiver.Decision.base_positive
#print axioms QuantumLearning.Receiver.Decision.swing_range
#print axioms QuantumLearning.Receiver.Decision.leading_range

