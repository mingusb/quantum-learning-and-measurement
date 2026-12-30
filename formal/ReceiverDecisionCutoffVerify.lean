import ReceiverDecisionCutoffWorst

/-!
# Convert the rational sup norm bounds to fractions of the measured mean amplitude
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


theorem cut_pos (a : ℕ) : 0 ≤ cutoff a := by
  unfold cutoff; positivity

theorem mean_pos : 0 < mean := div_pos bracketOffset400.1 (by norm_num)

theorem verified (p : FitData) (is : List (ℕ × ℕ)) {a b : ℕ}
    (hc : compare p (selectRows fine is) a b = true) :
    Thresholds p.m a b := by
  let ys := selectRows fine is
  change compare p ys a b = true at hc
  simp only [compare,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hvalid,hfits⟩,hl⟩,hu⟩ := hc
  have hk := hvalid
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨hd,hp⟩,hw⟩,_⟩,_⟩ := hk
  have hd' : (0:ℝ) < p.d := by exact_mod_cast hd
  have hp' : (0:ℝ) < p.u := by exact_mod_cast hp
  have hw' : (0:ℝ) < total ys := by exact_mod_cast hw
  have hn : (0:ℝ) < units := by norm_num [units]
  constructor
  · intro z M hz
    apply le_trans _ (fits_lower p is hvalid hz)
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right reference_bound.2 (show (0:ℝ) ≤ 1200 by norm_num)) (cut_pos a))
    change (a:ℝ)/units * (recordHi/1200) ≤ low p ys
    rw [low,div_mul_div_comm,div_le_div_iff₀ (by positivity) (mul_pos hp' hw')]
    have hr : (a:ℝ)*recordHi*p.u*total ys ≤ ((attest p ys).lo:ℝ)*1200*units := by
      exact_mod_cast hl
    linarith only [hr]
  · refine ⟨trial p.b p.d,fun v hv => (fits_upper hd hfits v hv).trans ?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right reference_bound.1 (show (0:ℝ) ≤ 1200 by norm_num)) (cut_pos b))
    rw [cutoff,div_mul_div_comm,div_le_div_iff₀ hd' (by positivity)]
    have hr : (p.u:ℝ)*1200*units ≤ (b:ℝ)*recordLo*p.d := by exact_mod_cast hu
    linarith only [hr]

end QuantumLearning.Receiver.Decision.Drift.Cutoff

#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.cut_pos
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.mean_pos
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.verified

