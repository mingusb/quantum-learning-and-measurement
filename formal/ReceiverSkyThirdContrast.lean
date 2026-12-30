import ReceiverSkyOddCubic

/-!
# Symmetrization of the probability of an outcome after three phase uses
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def powers3 (A B C D : H) (z : ℂ) : H :=
  (A+z^2 • C)+(z • B+z^3 • D)

theorem third_contrast (A B C D : H) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖powers3 A B C D z‖^2 - ‖powers3 A B C D (-z)‖^2 =
      4*(z * (⟪A,B⟫_ℂ+⟪C,D⟫_ℂ)+conj z*⟪C,B⟫_ℂ+z^3*⟪A,D⟫_ℂ).re := by
  have h : conj z*z=1 := by rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,hz];norm_num
  have ht : powers3 A B C D (-z) = (A+z^2 • C)-(z • B+z^3 • D) := by
    simp only [powers3,neg_sq,show (-z)^3=-(z^3) by ring,neg_smul]
    abel
  rw [ht,powers3,norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ)]
  have he : ⟪A+z^2 • C,z • B+z^3 • D⟫_ℂ =
      z * (⟪A,B⟫_ℂ+⟪C,D⟫_ℂ)+conj z*⟪C,B⟫_ℂ+z^3*⟪A,D⟫_ℂ := by
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,map_pow]
    linear_combination (conj z*⟪C,B⟫_ℂ+z*(conj z*z+1)*⟪C,D⟫_ℂ)*h
  rw [he]
  simp only [RCLike.re_to_complex]
  ring


end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.third_contrast
