import ReceiverSkyBranchSum

/-!
# Two explicit pairs of opposite phases suffice against all adaptive readouts
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def pairScore (P : ℂ → ℝ) (z : ℂ) : ℝ := (P z + (1-P (-z)))/2

theorem adverse_pair {P : ℂ → ℝ} (h : classicalRecord 3 P) :
    pairScore P corner ≤ 1/2+Real.sqrt 14/8 ∨
    pairScore P (conj corner) ≤ 1/2+Real.sqrt 14/8 := by
  obtain ⟨ha,hb⟩ := both_labels h
  have hx : certifiedPath P := all_paths ha
  have hy : certifiedPath (fun z => 1-P z) := all_paths hb
  have hc : folded (fun z => 1-P z) corner = -folded P corner := by unfold folded;ring
  have hw : weigh P + weigh (fun z => 1-P z) = 7 := by unfold weigh;ring
  unfold certifiedPath at hx hy
  rw [hc,abs_neg] at hy
  have hi : Real.sqrt 14 * folded P corner ≤ 7/2 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans
      (by linarith only [hx,hy,hw])
  have hj := mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg 14)
  rw [← mul_assoc,← sq,Real.sq_sqrt (by norm_num)] at hj
  unfold folded at hj
  unfold pairScore
  by_contra! hh
  linarith only [hh.1,hh.2,hj]

theorem adverse_readout_pair {P : ℂ → ℝ} (h : readoutTree 3 P) :
    ∃ z : ℂ, (z = corner ∨ z = conj corner) ∧ ‖z‖ = 1 ∧
      z.re = splitFactor ∧ (-z).re = -splitFactor ∧
      pairScore P z ≤ 1/2+Real.sqrt 14/8 ∧
      3.229 < 100*(1-pairScore P z) ∧
      1-arcValue splitFactor < (1-0.325)*(1-pairScore P z) := by
  obtain ⟨Q,ht,he⟩ := extend_tree h
  obtain ⟨z,hm,hz,hr,hs⟩ : ∃ z : ℂ, (z = corner ∨ z = conj corner) ∧ ‖z‖ = 1 ∧
      z.re = splitFactor ∧ pairScore Q z ≤ 1/2+Real.sqrt 14/8 := by
    rcases adverse_pair ht with h₁|h₂
    · exact ⟨corner,.inl rfl,corner_unit,rfl,h₁⟩
    · exact ⟨conj corner,.inr rfl,(Complex.norm_conj _).trans corner_unit,rfl,h₂⟩
  have heq : pairScore Q z = pairScore P z := by
    rw [pairScore,pairScore,he z hz,he _ ((norm_neg _).trans hz)]
  rw [heq] at hs
  have hh : pairScore P z < 0.96770718 := by
    apply hs.trans_lt
    have hv := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 14)
    nlinarith only [hv,Real.sqrt_nonneg 14]
  exact ⟨z,hm,hz,hr,by rw [Complex.neg_re,hr],hs,by linarith only [hh],
    by linarith only [hh,quarter_probabilities.2.2.1]⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.adverse_pair
#print axioms QuantumLearning.Receiver.Decision.Sky.adverse_readout_pair
