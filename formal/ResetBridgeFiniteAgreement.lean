import ResetBridgeFiniteExact
import ResetBridgeFiniteColumns

/-!
# Error relative to the exact experiment and to its limiting value
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

theorem scaled_limit (w : Row) (h0 : domainOK w = true) (h1 : limitOK w = true) :
    limitValue w ∈ Icc (atScale w.aLo + atScale w.bLo) (atScale w.aHi + atScale w.bHi) := by
  obtain ⟨ha,hu,_,_,h⟩ := calibration w h0
  have hb := limit_transfer w h1
  rw [ha,hu] at hb
  obtain ⟨hl,hh,he,he',hx,hx'⟩ := hb
  have hp : 0 ≤ atScale w.p := scaled_nonneg _
  have ht := sub_nonneg.mpr h.factor.2
  have hj₀ := Real.le_sqrt_of_sq_le hl
  have hj₁ := Real.sqrt_le_iff.mpr ⟨scaled_nonneg _,hh⟩
  have hz : (Real.sqrt (prob w) + Real.sqrt (1-stop w))^2 =
      prob w + (1-stop w) + 2*Real.sqrt (prob w * (1-stop w)) := by
    rw [Real.sqrt_mul h.prior.1,add_sq,Real.sq_sqrt h.prior.1,Real.sq_sqrt ht]
    ring
  have hg₀ := hx.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hj₀ (show (0:ℝ) ≤ 2 by norm_num))) hp))
  have hg₁ := (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hj₁ (show (0:ℝ) ≤ 2 by norm_num))) hp)).trans hx'
  unfold limitValue limiting earlyPart latePart
  rw [hz]
  exact ⟨add_le_add (Real.le_sqrt_of_sq_le he) (Real.le_sqrt_of_sq_le hg₀),
    add_le_add (Real.sqrt_le_iff.mpr ⟨scaled_nonneg _,he'⟩)
      (Real.sqrt_le_iff.mpr ⟨scaled_nonneg _,hg₁⟩)⟩

def savedGap (w : Row) := |atScale w.reportedLimit - atScale w.reportedDirect|

theorem agreement (w : Row) (h : pass w = true) :
    Domain probe (prob w) (stop w) ∧
    |limitValue w - atScale w.reportedLimit| ≤ 0.0000000000000006 ∧
    |directValue w - atScale w.reportedDirect| ≤ 0.0000000000000012 ∧
    savedGap w ≤ 0.000000023683058300 ∧
    directValue w ≤ limitValue w ∧ discrepancy w ≤ 0.000000023683059170 := by
  simp only [pass, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,_⟩ := h
  have hp := (calibration w h0).2.2.2.2
  obtain ⟨hf,ht⟩ := scaled_finite w h0 h1 h2 h3
  obtain ⟨hl,hh⟩ := scaled_limit w h0 h4
  obtain ⟨ha,hb,hc,hd,he,hg⟩ := columns_transfer w h5
  obtain ⟨hi,hj⟩ := gap_transfer w h6
  have hr := ht.trans (hi.trans hl)
  refine ⟨hp,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_,hr,?_⟩
  · linarith only [ha,hl]
  · linarith only [hb,hh]
  · linarith only [hc,hf]
  · linarith only [hd,ht]
  · rw [savedGap, abs_of_nonneg (sub_nonneg.mpr he)]
    linarith only [hg]
  rw [discrepancy, abs_of_nonneg (sub_nonneg.mpr hr)]
  linarith only [hf,hh,hj]

end QuantumLearning.GatePair.Three.FiniteTest

#print axioms QuantumLearning.GatePair.Three.FiniteTest.scaled_limit
#print axioms QuantumLearning.GatePair.Three.FiniteTest.agreement

