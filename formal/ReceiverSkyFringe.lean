import ReceiverSkyProjectedTwins

/-!
# Periodic binary readout and the nearest half-turn
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver Metric

theorem readout_period (M : Readout Bool) (j : Bool) :
    Function.Periodic (fun t => prob M t j) π := by
  intro x
  simp only [prob,intensity,Real.cos_add_pi,Real.sin_add_pi]
  ring

theorem phase_test_bound (M : Readout Bool) (a b : ℝ)
    {h : ℝ} (hh : h ≤ π/2) (k : ℤ) (hk : |b-a-k*π| ≤ h) :
    (prob M a false + prob M b true)/2 ≤ (1+Real.sin h)/2 := by
  let L : Phase ℝ := ⟨LinearMap.id,fun x => by simp⟩
  let e := b-a-k*π
  have hp : prob M (b-k*π) true = prob M b true := by
    have hi := (readout_period M true).zsmul (-k) b
    simpa only [zsmul_eq_mul,Int.cast_neg,neg_mul,sub_eq_add_neg] using hi
  have hc : (prob M a false + prob M b true)/2 ≤ odds e ⊥ := by
    apply success_bound (anchored (coherent L M) a)
    intro x hx
    rw [Submodule.mem_bot] at hx
    subst x
    change _ ≤ (prob M (a+0) false + prob M (a+(0+e)) true)/2
    rw [add_zero,zero_add,show a+e = b-k*π by unfold e;ring,hp]
  refine hc.trans ?_
  rw [odds,separation,clip,Submodule.bot_coe,infDist_singleton,dist_zero_right,
    Real.norm_eq_abs,min_eq_left (hk.trans hh)]
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ |e| by linarith [Real.pi_pos,abs_nonneg e]) hh hk
  linarith only [hs]

theorem nearest_turn (x : ℝ) : ∃ k : ℤ, |x - k*π| ≤ π/2 := by
  refine ⟨round (x/π),?_⟩
  have hh := abs_sub_round (x/π)
  rw [show x - ↑(round (x/π))*π = (x/π-↑(round (x/π)))*π by
    rw [sub_mul,div_mul_cancel₀ _ Real.pi_ne_zero],abs_mul,abs_of_pos Real.pi_pos]
  linarith only [mul_le_mul_of_nonneg_right hh Real.pi_pos.le]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.readout_period
#print axioms QuantumLearning.Receiver.Decision.Sky.phase_test_bound
#print axioms QuantumLearning.Receiver.Decision.Sky.nearest_turn
