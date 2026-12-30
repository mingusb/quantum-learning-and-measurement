import ReceiverSkyThirdContrast

/-!
# The four signed responses reduce to an odd cubic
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

def folded (P : ℂ → ℝ) (z : ℂ) := (P z - P (-z) + (P (conj z) - P (-(conj z))))/2

def cubeShadow (P : ℂ → ℝ) := ∃ c d : ℝ, ∀ z : ℂ, ‖z‖ = 1 →
  folded P z = c*z.re + d*z.re^3

theorem real_third (z : ℂ) (hz : ‖z‖ = 1) : (z^3).re = 4*z.re^3 - 3*z.re := by
  have ht : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hz,one_pow]
  rw [pow_succ,pow_two]
  simp only [Complex.mul_re,Complex.mul_im]
  linear_combination -3*z.re*ht

theorem pair_real (a b c z : ℂ) (hz : ‖z‖ = 1) :
    (4*(z*a+conj z*b+z^3*c).re+4*(conj z*a+z*b+(conj z)^3*c).re)/2 =
      (4*(a.re+b.re-3*c.re))*z.re+16*c.re*z.re^3 := by
  rw [← map_pow]
  simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,real_third z hz]
  ring

theorem powers3_shadow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C D : H) : cubeShadow (fun z => ‖powers3 A B C D z‖^2) := by
  let a := ⟪A,B⟫_ℂ+⟪C,D⟫_ℂ
  let b := ⟪C,B⟫_ℂ
  let c := ⟪A,D⟫_ℂ
  refine ⟨4*(a.re+b.re-3*c.re),16*c.re,?_⟩
  intro z hz
  simp only [folded]
  rw [third_contrast _ _ _ _ _ hz,third_contrast _ _ _ _ _ ((Complex.norm_conj z).trans hz),
    starRingEnd_self_apply]
  exact pair_real a b c z hz

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.real_third
#print axioms QuantumLearning.Receiver.Decision.Sky.pair_real
#print axioms QuantumLearning.Receiver.Decision.Sky.powers3_shadow
