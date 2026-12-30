import ReceiverSkyQuarter

/-!
# Opposite phases interchange the two axes of the contact region
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

variable {p q : Uniform.Run}

lemma rotate_ray (a : Circle) (θ : ℝ) : ray a (θ+π/2) = Complex.I * ray a θ := by
  rw [ray,ray,rotation_apply,rotation_apply,Circle.coe_exp,Circle.coe_exp,
    Complex.exp_mul_I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Complex.ofReal_neg,← Complex.ofReal_cos,← Complex.ofReal_sin]
  linear_combination (-(a:ℂ)*(Real.sin θ:ℂ))*Complex.I_mul_I

lemma turn_ray (ht : q.T = p.T) (hf : ∀ t, q.E t = -p.E t) (a : Circle) (θ : ℝ) :
    q.along a θ = p.along a (θ+π/2) := by
  have hf' (t : ℝ) : p.E t = -q.E t := by rw [hf,neg_neg]
  rw [Uniform.Run.along,Uniform.Run.along,p.transport_apply,q.transport_apply,
    rotate_ray,turn_endpoint ht.symm hf',norm_mul,Complex.norm_I,one_mul]

lemma reciprocal_ray (p : Uniform.Run) (θ : ℝ) :
    |(p.along p.axis θ ^ 2)⁻¹ - 1 - 2*p.magnitude*Real.cos (2*θ)| ≤ 14*p.ξ^2 :=
  p.reciprocal_error (p.ray_square p.axis θ).1 (p.radial_miss θ) (p.ray_square p.axis θ).2

def twinExcess (p q : Uniform.Run) (a : Circle) (θ : ℝ) :=
  max ((p.along a θ ^ 2)⁻¹ - (q.along a θ ^ 2)⁻¹) 0

lemma twin_error (ht : q.T = p.T) (hf : ∀ t, q.E t = -p.E t) (θ : ℝ) :
    |twinExcess p q p.axis θ - 2*p.linearExcess θ| ≤ 28*p.ξ^2 := by
  have h1 := abs_le.mp (reciprocal_ray p θ)
  have h2 := abs_le.mp (reciprocal_ray p (θ+π/2))
  rw [show 2*(θ+π/2) = 2*θ + π by ring,Real.cos_add_pi] at h2
  rw [twinExcess,turn_ray ht hf,Uniform.Run.linearExcess,mul_max_of_nonneg _ _
    (show (0:ℝ)≤2 by norm_num),mul_zero]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.rotate_ray
#print axioms QuantumLearning.Receiver.Decision.Sky.turn_ray
#print axioms QuantumLearning.Receiver.Decision.Sky.reciprocal_ray
#print axioms QuantumLearning.Receiver.Decision.Sky.twin_error
