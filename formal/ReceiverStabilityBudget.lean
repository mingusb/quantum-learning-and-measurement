import ReceiverStabilityWeights

/-!
# A Cauchy–Schwarz budget depending only on the block lengths
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

def budget (ns : List ℕ) := (ns.map fun n => (visibility n * n)^2).sum

theorem budget_nonneg (ns : List ℕ) : 0 ≤ budget ns := by
  induction ns with
  | nil => exact le_rfl
  | cons n ns ih => exact add_nonneg (sq_nonneg _) ih

theorem block_drift (w : Fit) (h : permitted ε ps) :
    (original w ps * (visibility ps.length * drift w ps))^2 ≤
      (original w ps)^2 * ((visibility ps.length * ps.length)^2 * (6*ε)^2) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (drift_bound w h) 2
  rw [sq_abs] at hh
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [mul_pow,mul_pow,mul_assoc]
  rw [mul_pow] at hh
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem cumulative (w : Fit) (h : permitted ε gs.flatten) :
    offset w gs ^ 2 ≤ planValue w (grouped gs) * (budget (gs.map List.length) * (6*ε)^2) := by
  induction gs with
  | nil => simp [offset,planValue,grouped]
  | cons ps gs ih =>
    have ht : permitted ε gs.flatten := fun p hp => h p (List.mem_append_right _ hp)
    have hp := block_drift w (permissible_block h List.mem_cons_self)
    have he : planValue w (grouped (ps::gs)) =
        original w ps ^ 2 + planValue w (grouped gs) := by
      simp only [planValue,grouped,original,List.map_cons,List.sum_cons,old_length]
    have hb : budget ((ps::gs).map List.length) =
        (visibility ps.length * ps.length)^2 + budget (gs.map List.length) := rfl
    rw [he,hb,add_mul _ _ ((6*ε)^2)]
    exact combine (sq_nonneg _) (plan_nonneg _ _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (budget_nonneg _) (sq_nonneg _)) hp (ih ht)

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.budget_nonneg
#print axioms QuantumLearning.Receiver.Robust.block_drift
#print axioms QuantumLearning.Receiver.Robust.cumulative

