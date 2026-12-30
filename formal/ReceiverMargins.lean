import ReceiverSharpWindow
import ReceiverProtectedOptimum
import ReceiverProtectedTable

/-!
# The two normalized gaps against a different partition
-/

noncomputable section
namespace QuantumLearning.Receiver

set_option maxRecDepth 9000
set_option maxHeartbeats 2400000

def nearK : ℕ := 37000000
def farK : ℕ := 3750
def nearGap : ℕ := 2900000
def farGap : ℕ := 341000000000

def detourPrice : ℝ := inflate nearK focusCeiling (200*shift storedRadius)
def splitPrice : ℝ := inflate farK cutCeiling (200*shift protectedRadius)

theorem nearK_pos : 0 < (nearK:ℝ) := Nat.cast_pos.mpr (by decide)
theorem farK_pos : 0 < (farK:ℝ) := Nat.cast_pos.mpr (by decide)

theorem verified_detour : detourPrice < precisionAt (fiveLow-nearGap) units16 := by
  have he : shift storedRadius = ((85000000000000000:ℕ) : ℝ) := by
    norm_num [shift,storedRadius]
  rw [detourPrice,he]
  exact sharp_envelope_lt (by decide) units16_pos (by decide +kernel)

theorem verified_split : splitPrice < precisionAt (left17-farGap) units17 := by
  have he : shift protectedRadius = ((850000000000000000000:ℕ) : ℝ) := by
    norm_num [shift,protectedRadius]
  rw [splitPrice,he]
  exact sharp_envelope_lt (by decide) units17_pos (by decide +kernel)

theorem protected_floor (w : Fit) : precisionAt left17 units17 ≤ fullPrice w := by
  have h := full_price_bound w corrected_scale corrected_input corrected_valid
  rw [centered_rate corrected_center] at h
  change ((correctedSignal:ℝ)*1/controlScale)^2 /
    ((totalCost controlScale correctedEntries:ℝ) / (scaledCost controlScale:ℝ)^200) ≤ _ at h
  apply le_trans _ h
  have hl := to_lower units17_pos (Nat.mul_pos (pow_pos corrected_scale 2)
    (cost_pos _ corrected_scale)) protected_left_check
  push_cast at hl
  apply le_trans hl
  rw [mul_one,div_pow]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  exact le_of_eq (by ring)

theorem split_strict (w : Fit) : splitPrice < fullPrice w :=
  verified_split.trans ((precision_lt units17_pos (by decide +kernel :
    left17-farGap < left17)).trans_le (protected_floor w))

theorem detour_bound {w : Fit} (hw : Window storeFit.center storedRadius w)
    {gs : List (List Panel)} (hg : Proper gs) (ht : gs.flatten = template) (hn : gs ≠ selected) :
    planValue w gs ≤ detourPrice := by
  have he : gs.map List.length ≠ [46,38,33,37,46] := fun hlen =>
    hn (same_groups (ht.trans selected_inputs.symm) (hlen.trans selected_lengths.symm))
  have hx := sharp_plan_drift hw nearK_pos gs
  rw [ht,template_size,Nat.cast_ofNat] at hx
  exact hx.trans (price_increase nearK_pos (alternate_focus hg ht he))

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.nearK_pos
#print axioms QuantumLearning.Receiver.farK_pos
#print axioms QuantumLearning.Receiver.verified_detour
#print axioms QuantumLearning.Receiver.verified_split
#print axioms QuantumLearning.Receiver.protected_floor
#print axioms QuantumLearning.Receiver.split_strict
#print axioms QuantumLearning.Receiver.detour_bound

