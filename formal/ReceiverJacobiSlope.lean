import ReceiverJacobiChecks

/-!
# Relative response of the exact nominal five-block experiment
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


set_option maxHeartbeats 9000000

def gainLo : ℝ := 172845549/10^11
def gainHi : ℝ := 172845561/10^11

theorem scalar_limits :
    gainLo * top < sumAll lo rows limits ∧
      sumAll hi rows limits < gainHi * low^2 := by
  norm_num [sumAll,rows,limits,lo,hi,unit,Row.left,Row.right,Row.lower,Row.upper,
    visibility,List.zipWith,gainLo,gainHi,top,low]

theorem response {w : Fit} (hw : Window storeFit.center storedRadius w)
    (he : best Stored location = planValue w selected) (v : ℝ) :
    gainLo * planValue w selected < offset w (atlas v) ∧
      offset w (atlas v) < gainHi * planValue w selected := by
  have hp : List.Forall₂ (Envelope w) rows (grouped (atlas v)) := by
    rw [selected_group]; exact certified hw
  obtain ⟨ha,hb⟩ := offset_bounds hw window_ok hp
  have hh := pow_pos reference_pos 2
  refine ⟨lt_of_lt_of_le ?_ ha,lt_of_le_of_lt hb ?_⟩
  · calc
      _ ≤ gainLo * (top*reference^2) :=
        mul_le_mul_of_nonneg_left (plan_ceiling he) (by norm_num [gainLo])
      _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right scalar_limits.1 hh
  · calc
      _ < gainHi * low^2 * reference^2 := mul_lt_mul_of_pos_right scalar_limits.2 hh
      _ = gainHi * (low*reference)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (five_lower w) (by norm_num [gainHi])

theorem changed_slope {w : Fit} (hw : Window storeFit.center storedRadius w)
    (he : best Stored location = planValue w selected) (v : ℝ) :
    1 + gainLo < total w (atlas v) / planValue w selected ∧
      total w (atlas v) / planValue w selected < 1 + gainHi := by
  obtain ⟨a,b⟩ := response hw he v
  rw [lt_div_iff₀ (selected_pos _),div_lt_iff₀ (selected_pos _),total]
  constructor <;> linarith only [a,b]

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.scalar_limits
#print axioms QuantumLearning.Receiver.Robust.Jacobi.response
#print axioms QuantumLearning.Receiver.Robust.Jacobi.changed_slope

