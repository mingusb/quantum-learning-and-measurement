import DustUniformEnergy

/-!
# An explicit cubic remainder for the net probability of a contact
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

theorem near : |1-p.detJ| ≤ 3*p.ξ^2 := by
  have ha := abs_le.mp p.det_error
  have hc := mul_le_mul_of_nonneg_left p.quarter (sq_nonneg p.ξ)
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hc,p.energy_nonneg,p.energy_upper,sq_nonneg p.ξ]

theorem lower : 13/16 ≤ p.detJ := by
  linarith only [(abs_le.mp p.near).2,pow_le_pow_left₀ p.nonneg p.quarter 2]

theorem positive : 0 < p.detJ := lt_of_lt_of_le (by norm_num) p.lower

theorem net_error :
    |1/(4*p.detJ) - 1/4 - energy p.E p.T/2| ≤ 4*p.ξ^3 := by
  have np := p.nonneg
  have hp := p.positive
  have hn := p.energy_nonneg
  have he : 1/(4*p.detJ) - 1/4 - energy p.E p.T/2 =
      (-(p.detJ-(1-2*energy p.E p.T)) + 2*energy p.E p.T*(1-p.detJ))/(4*p.detJ) := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (show 0 < 4*p.detJ by positivity),div_le_iff₀ (by positivity)]
  have hm : |2*energy p.E p.T*(1-p.detJ)| ≤ 2*(p.ξ^2/12)*(3*p.ξ^2) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*energy p.E p.T by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left p.energy_upper (by norm_num)) p.near
      (abs_nonneg _) (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  have hc := mul_le_mul_of_nonneg_left p.quarter (show 0 ≤ p.ξ^3 by positivity)
  have hl := mul_le_mul_of_nonneg_left p.lower (show 0 ≤ p.ξ^3 by positivity)
  linarith only [p.det_error,hm,hc,hl,show 0 ≤ p.ξ^3 by positivity]

end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.near
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.lower
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.positive
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.net_error

