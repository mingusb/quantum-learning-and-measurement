import ResetBridgeFiniteAgreement

/-!
# Separating the largest error from every other tested setting
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def distinguished (w : Row) : Prop := prob w = 0.28 ∧ stop w = 0

theorem exact_peak (w : Row) (h : pass w = true) (hx : peakOK w = true) :
    distinguished w ∧ savedGap w = 0.000000023683058300 ∧
    0.000000023683059136 ≤ discrepancy w ∧ discrepancy w ≤ 0.000000023683059170 := by
  obtain ⟨hp,ht,hl,he⟩ := peak_transfer w hx
  obtain ⟨_,_,_,_,hlo,hhi⟩ := agreement w h
  simp only [pass, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,_⟩,_⟩,_⟩ := h
  have hf := (scaled_finite w h0 h1 h2 h3).2
  have hg := (scaled_limit w h0 h4).1
  refine ⟨⟨hp,ht⟩,?_,?_,hhi⟩
  · rw [savedGap, ← he,add_sub_cancel_left,abs_of_nonneg (by norm_num)]
  rw [discrepancy,abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith only [hl,hf,hg]

theorem away (w : Row) (h : pass w = true) (hx : ¬distinguished w) :
    discrepancy w ≤ 0.000000023676200000 := by
  have hs := (agreement w h).2.2.2.2.1
  have hn : peakOK w ≠ true := fun hi => hx (exact_peak w h hi).1
  simp only [pass,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,_⟩,_⟩,h5⟩ := h
  have hh := rest_transfer w (h5.resolve_right hn)
  have hf := (scaled_finite w h0 h1 h2 h3).1
  have hg := (scaled_limit w h0 h4).2
  rw [discrepancy,abs_of_nonneg (sub_nonneg.mpr hs)]
  linarith only [hf,hg,hh]

theorem maximal (w v : Row) (h : pass w = true) (h' : pass v = true)
    (hx : peakOK w = true) : discrepancy v ≤ discrepancy w := by
  by_cases hv : distinguished v
  · obtain ⟨h1,h2⟩ := (exact_peak w h hx).1
    unfold discrepancy limitValue directValue
    rw [hv.1,hv.2,h1,h2]
  exact (away v h' hv).trans ((show (0.000000023676200000:ℝ) ≤ 0.000000023683059136
    by norm_num).trans (exact_peak w h hx).2.2.1)

end QuantumLearning.GatePair.Three.FiniteTest

#print axioms QuantumLearning.GatePair.Three.FiniteTest.exact_peak
#print axioms QuantumLearning.GatePair.Three.FiniteTest.away
#print axioms QuantumLearning.GatePair.Three.FiniteTest.maximal

