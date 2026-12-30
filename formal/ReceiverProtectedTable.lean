import ReceiverFractionCheck
import ReceiverFeasible
import ReceiverBest
import ReceiverCeiling

/-!
# Protected precision with two unknown background components
-/

noncomputable section
namespace QuantumLearning.Receiver

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

abbrev Protected := Protocol 200 template
abbrev HasCut := Protocol 199 template

theorem Achieves.feasible {a : ℝ} (ha : Achieves a) (fit : Point) :
    a^2 ∈ informationSet Protected fit := by
  obtain ⟨f,h,hc,h0⟩ := ha.protocol
  exact ⟨f,_,h,hc,by simp [h0]⟩

theorem protected_attainable :
    ∃ a : ℝ, Achieves a ∧ precisionAt left17 units17 ≤ a^2 := by
  obtain ⟨a,ha,hs⟩ := realize_corrected corrected_input corrected_scale corrected_positive
    corrected_center corrected_valid
  refine ⟨a,ha,scaled_gain units17_pos (Nat.mul_pos (pow_pos corrected_scale 2)
    (cost_pos _ corrected_scale)) protected_left_check ?_⟩
  push_cast
  exact hs

theorem protected_range :
    precisionAt left17 units17 ≤ best Protected protectedFit ∧
    best Protected protectedFit ≤ (protectedCeiling : ℝ) ∧
    (protectedCeiling : ℝ) ≤ precisionAt right17 units17 := by
  have hc : Ceiling Protected protectedFit protectedCeiling :=
    fun _ _ => all_protected
  obtain ⟨a,ha,hl⟩ := protected_attainable
  have hu : 0 ≤ (protectedCeiling:ℝ) := Nat.cast_nonneg _
  exact ⟨hl.trans (hc.le_best hu (ha.feasible _)),hc.best_le hu,
    to_upper units17_pos protected_right_check⟩

theorem internal_cut :
    best HasCut protectedFit ≤ precisionAt cut17 units17 ∧
    best HasCut protectedFit < best Protected protectedFit := by
  have hc : Ceiling HasCut protectedFit cutCeiling := fun _ _ => protected_cut
  have h := (hc.best_le (Nat.cast_nonneg _)).trans (to_upper units17_pos protected_cut_check)
  exact ⟨h,lt_of_le_of_lt h ((precision_lt units17_pos protected_gap_check).trans_le
    protected_range.1)⟩

theorem protected_endpoints :
    (197843810502303:ℝ)/100000000000000000 ≤ normalized Protected protectedFit ∧
    normalized Protected protectedFit ≤ (197843810502304:ℝ)/100000000000000000 ∧
    normalized HasCut protectedFit ≤ (197450153181512:ℝ)/100000000000000000 := by
  have h1 := le_normalized units17_pos protected_range.1
  have h2 := normalized_le units17_pos (protected_range.2.1.trans protected_range.2.2)
  have h3 := normalized_le units17_pos internal_cut.1
  simpa only [left17,right17,cut17,units17,Nat.cast_ofNat] using And.intro h1 (And.intro h2 h3)

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Achieves.feasible
#print axioms QuantumLearning.Receiver.protected_attainable
#print axioms QuantumLearning.Receiver.protected_range
#print axioms QuantumLearning.Receiver.internal_cut
#print axioms QuantumLearning.Receiver.protected_endpoints

