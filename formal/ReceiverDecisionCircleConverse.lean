import ReceiverDecisionCircleLottery

/-!
# The opposing pair bounds the worst-case probability over the whole orbit
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

def secureCircle (R : Sensor (Tape Times) Bool) (b : ℝ) :=
  ∀ (a : ℝ), ∀ x ∈ constantSky, b ≤ average_success R (circular a) x - 1/2

theorem opposite_phases {R : Sensor (Tape Times) Bool} (hr : Lab R) {b : ℝ}
    (h : secureCircle R b) :
    2*b ≤ Real.sin (separation (circular 0) constantSky)^2 := by
  apply sign_upper (all_centered hr)
  intro x hx
  have h1 := h 0 x hx
  have h2 := h (0+π) x hx
  rw [antipodal] at h2
  have hi := random_identity R (circular 0) x
  unfold random_sign at hi
  linarith only [h1,h2,hi]

theorem ceiling_circle {R : Sensor (Tape Times) Bool} (hr : Lab R) {b : ℝ}
    (h : secureCircle R b) : b < 5195/10^72 := by
  have hn := (angle_range (circular 0) constantSky).1
  have hp := (angle_range (circular 0) constantSky).2
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith only [hp,Real.pi_pos])
  have hb := pow_le_pow_left₀ hs ((Real.sin_le hn).trans opposition_bound) 2
  linarith only [hb,opposite_phases hr h]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.opposite_phases
#print axioms QuantumLearning.Receiver.Decision.ceiling_circle

