import ReceiverSkyTwin

/-!
# Integrated error for distinguishing a quarter-orbit change
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory

lemma twin_cont (p q : Uniform.Run) (a : Circle) :
    Continuous (twinExcess p q a) := by
  have h (s : Uniform.Run) := ((s.along_cont a).pow 2).inv₀
    (fun θ => pow_ne_zero _ (s.along_pos a θ).ne')
  exact ((h p).sub (h q)).max continuous_const

lemma twin_integral {p q : Uniform.Run} (ht : q.T = p.T) (hf : ∀ t, q.E t = -p.E t) :
    |(∫ θ in -π..π, twinExcess p q p.axis θ) - 8*p.magnitude| ≤ 28*p.ξ^2*(2*π) := by
  have hc : Continuous (fun θ => 2*p.linearExcess θ) := by
    unfold Uniform.Run.linearExcess
    fun_prop
  have hl : -π ≤ π := by linarith [Real.pi_pos]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -π) (b := π) (f := fun θ => twinExcess p q p.axis θ - 2*p.linearExcess θ)
    (C := 28*p.ξ^2) (fun θ _ => by rw [Real.norm_eq_abs]; exact twin_error ht hf θ)
  rw [intervalIntegral.integral_sub ((twin_cont p q p.axis).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const_mul,p.linear_integral,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)] at he
  rw [show 2*(4*p.magnitude) = 8*p.magnitude by ring,
    show π - -π = 2*π by ring] at he
  exact he
end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.twin_cont
#print axioms QuantumLearning.Receiver.Decision.Sky.twin_integral
