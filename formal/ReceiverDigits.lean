import ReceiverOnlyOne

/-!
# The numerical margins in normalized slope units
-/

noncomputable section
namespace QuantumLearning.Receiver

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem normalized_margin {q u : ℝ} {l g d : ℕ}
    (hq : 0 ≤ q) (hd : 0 < d) (hg : g ≤ l) (hc : q < precisionAt (l-g) d)
    (hu : precisionAt l d ≤ u) :
    Real.sqrt q / reference + (g:ℝ)/d < Real.sqrt u / reference := by
  have ha := Real.sqrt_lt_sqrt (x:=q) (y:=precisionAt (l-g) d) hq hc
  have hb := Real.sqrt_le_sqrt hu
  have h1 : 0 ≤ ((l-g:ℕ):ℝ)*reference/d :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) reference_pos.le) (Nat.cast_pos.mpr hd).le
  have h2 : 0 ≤ (l:ℝ)*reference/d :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) reference_pos.le) (Nat.cast_pos.mpr hd).le
  rw [precisionAt,Real.sqrt_sq h1,Nat.cast_sub hg,sub_mul,sub_div] at ha
  rw [precisionAt,Real.sqrt_sq h2] at hb
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ reference_pos,sub_mul,div_mul_cancel₀ _ reference_pos.ne',
    div_mul_eq_mul_div]
  linarith

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem compulsory_margin {w : Fit} (hw : Window storeFit.center storedRadius w)
    {gs : List (List Panel)} (hg : Proper gs) (ht : gs.flatten = template) (hn : gs ≠ selected) :
    Real.sqrt (planValue w gs)/reference + 290/1000000000000 <
      Real.sqrt (planValue w selected)/reference := by
  have h := normalized_margin (plan_nonneg w gs) units16_pos (by decide +kernel : nearGap ≤ fiveLow)
    ((detour_bound hw hg ht hn).trans_lt verified_detour) (selected_lower w)
  norm_num [nearGap,units16] at h ⊢
  linarith only [h]

theorem protected_margin (w : Fit) :
    Real.sqrt splitPrice/reference + 341/100000000 < Real.sqrt (fullPrice w)/reference := by
  have h := normalized_margin split_nonneg units17_pos
    (by decide +kernel : farGap ≤ left17) verified_split (protected_floor w)
  norm_num [farGap,units17] at h ⊢
  linarith only [h]

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.normalized_margin
#print axioms QuantumLearning.Receiver.compulsory_margin
#print axioms QuantumLearning.Receiver.protected_margin

