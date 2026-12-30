import ReceiverSkyThreeQueries

/-!
# Norm-preserving operations for a two-interval one-qubit receiver
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def mixGate (u v : ℝ) := two u v v (-u)

theorem mix_action (u v : ℝ) (x : Qubit) :
    mixGate u v x = ket (u*x 0+v*x 1) (v*x 0-u*x 1) := by
  simp only [mixGate,two_apply,neg_mul,sub_eq_add_neg]

theorem mix_norm {u v : ℝ} (h : u^2+v^2=1) (x : Qubit) :
    ‖mixGate u v x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [mix_action,qubit_norm,ket_zero,ket_one,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  linear_combination ((x 0).re^2+(x 0).im^2+(x 1).re^2+(x 1).im^2)*h

def layerMix {u v : ℝ} (h : u^2+v^2=1) : Qubit →ₗᵢ[ℂ] Qubit where
  toLinearMap := mixGate u v
  norm_map' := mix_norm h

def shift (z : ℂ) := two 1 0 0 z

theorem shift_action (z : ℂ) (x : Qubit) : shift z x = ket (x 0) (z*x 1) := by
  simp only [shift,two_apply,zero_mul,one_mul,zero_add,add_zero]

theorem shift_norm {z : ℂ} (hz : ‖z‖ = 1) (x : Qubit) : ‖shift z x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [shift_action,qubit_norm,ket_zero,ket_one,norm_mul,hz,one_mul]

theorem shift_twice (z : ℂ) (x : Qubit) : shift z (shift z x) = shift (z^2) x := by
  simp only [shift_action,ket_zero,ket_one,pow_two,mul_assoc]

def splitFactor := Real.sqrt 2/2

theorem split_sq : splitFactor^2 = 1/2 := by
  unfold splitFactor
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

def plusMinus := mixGate splitFactor splitFactor

theorem pm_norm (x : Qubit) : ‖plusMinus x‖ = ‖x‖ :=
  mix_norm (by rw [split_sq];norm_num) x

theorem sum_output (x : Qubit) : ‖(plusMinus x) 0‖^2 = ‖x 0+x 1‖^2/2 := by
  rw [plusMinus,mix_action,ket_zero,← mul_add,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,split_sq]
  ring

theorem output_cross (x : Qubit) (hx : ‖x‖ = 1) :
    ‖(plusMinus x) 0‖^2 = (1+2*(x 1 * conj (x 0)).re)/2 := by
  have h := qubit_norm x
  rw [hx,one_pow] at h
  rw [sum_output,norm_add_sq (𝕜:=ℂ)]
  simp only [RCLike.inner_apply,RCLike.re_to_complex]
  linarith only [h]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.mix_action
#print axioms QuantumLearning.Receiver.Decision.Sky.mix_norm
#print axioms QuantumLearning.Receiver.Decision.Sky.shift_action
#print axioms QuantumLearning.Receiver.Decision.Sky.shift_norm
#print axioms QuantumLearning.Receiver.Decision.Sky.shift_twice
#print axioms QuantumLearning.Receiver.Decision.Sky.split_sq
#print axioms QuantumLearning.Receiver.Decision.Sky.pm_norm
#print axioms QuantumLearning.Receiver.Decision.Sky.sum_output
#print axioms QuantumLearning.Receiver.Decision.Sky.output_cross
