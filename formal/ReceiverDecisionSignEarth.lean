import ReceiverDecisionSignOptimal

/-!
# The cost of an unknown overall sign for the tabulated field
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


theorem quadratic_excess {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (N : Submodule ℝ E) :
    signOdds e N - 1/2 = 2*(odds e N - 1/2)^2 := by
  unfold signOdds odds
  ring

theorem sign_known_background :
    12991023049084794/10^79 < signOdds earth ⊥ - 1/2 ∧
      signOdds earth ⊥ - 1/2 < 12991023049084796/10^79 := by
  rw [quadratic_excess]
  obtain ⟨a,b⟩ := known_excess
  have h := lt_trans (by norm_num : (0:ℝ) < 25486293423215541/10^48) a
  constructor
  · linarith only [pow_lt_pow_left₀ a (by norm_num) (by decide : (2:ℕ) ≠ 0)]
  · linarith only [pow_lt_pow_left₀ b h.le (by decide : (2:ℕ) ≠ 0)]

theorem sign_constant_background :
    4190399196/10^77 < signOdds earth offsetSpace - 1/2 ∧
      signOdds earth offsetSpace - 1/2 < 4190399209/10^77 := by
  rw [quadratic_excess]
  obtain ⟨a,b⟩ := fitted_excess
  have h := lt_trans (by norm_num : (0:ℝ) < 14474804311/10^44) a
  constructor
  · linarith only [pow_lt_pow_left₀ a (by norm_num) (by decide : (2:ℕ) ≠ 0)]
  · linarith only [pow_lt_pow_left₀ b h.le (by decide : (2:ℕ) ≠ 0)]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.quadratic_excess
#print axioms QuantumLearning.Receiver.Decision.sign_known_background
#print axioms QuantumLearning.Receiver.Decision.sign_constant_background

