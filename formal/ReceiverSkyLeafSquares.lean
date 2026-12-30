import ReceiverSkySpinGuarantee

/-!
# A two-square certificate for a transcript of three fresh measurements
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def leafCross (b c d : ℂ) := (b+c*conj b+d*conj c-d).re
def leafWeight (b c d : ℂ) :=
  5+3*‖b‖^2+3*‖c‖^2+5*‖d‖^2+2*c.re+2*(d*conj b).re

theorem certificate_real (a b c d k : ℝ) (h : k^2 = 7) :
    2*k*(a*b+c*b+c*d-a*d) ≤ 5*a^2+3*b^2+3*c^2+5*d^2+2*a*c+2*b*d := by
  have hf : 3*(5*a^2+3*b^2+3*c^2+5*d^2+2*a*c+2*b*d-2*k*(a*b+c*b+c*d-a*d)) =
      (3*c+a-k*(b+d))^2+2*(k*a-b+2*d)^2 := by
    linear_combination -((b+d)^2+2*a^2)*h
  linarith only [hf,sq_nonneg (3*c+a-k*(b+d)),sq_nonneg (k*a-b+2*d)]

theorem certificate_complex (b c d : ℂ) (k : ℝ) (h : k^2=7) :
    2*k*leafCross b c d ≤ leafWeight b c d := by
  simp only [leafCross,leafWeight,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply]
  linarith only [certificate_real 1 b.re c.re d.re k h,
    certificate_real 0 b.im c.im d.im k h]

def pairSum (u v w : ℂ) := u*v+u*w+v*w

theorem unit_reverse {u v w : ℂ} (h : ‖u‖=1) (j : ‖v‖=1) (k : ‖w‖=1) :
    u*v*w*conj (u+v+w) = pairSum u v w := by
  have hu (x : ℂ) (hx : ‖x‖=1) : x*conj x = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,hx];norm_num
  simp only [pairSum,map_add]
  linear_combination (v*w)*hu u h+(u*w)*hu v j+(u*v)*hu w k

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.certificate_real
#print axioms QuantumLearning.Receiver.Decision.Sky.certificate_complex
#print axioms QuantumLearning.Receiver.Decision.Sky.unit_reverse
