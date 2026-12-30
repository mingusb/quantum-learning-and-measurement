import ReceiverProtocol
import ReceiverAllCuts

/-!
# Upper bounds for the complete template with and without a compulsory cut
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem budgets : Endpoints distances allowance cutCeiling := by
  intro k hl hu
  rw [distances_size] at hu
  exact all_boundaries k hl hu

variable {f : Direction → ℝ → ℝ} {s : ℝ}

theorem all_protected {limit : ℕ} (h : Protocol limit template f s) (hc : Selective f 1) :
    1 ≤ (s - f (residual protectedFit) 0 ^ 2) * protectedCeiling := by
  refine h.bound budgets ?_ (fun _ => full_bound) protected_cover hc
  exact Nat.cast_le.mpr protected_order.le

theorem protected_cut (h : Protocol 199 template f s) (hc : Selective f 1) :
    1 ≤ (s - f (residual protectedFit) 0 ^ 2) * cutCeiling := by
  refine h.bound budgets le_rfl ?_ protected_cover hc
  intro hn
  rw [distances_size] at hn
  omega

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.budgets
#print axioms QuantumLearning.Receiver.all_protected
#print axioms QuantumLearning.Receiver.protected_cut

