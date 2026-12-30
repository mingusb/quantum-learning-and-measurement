import ReceiverSkyBudget

/-!
# Recovering both crossing laws forces exact recovery of each of their three messages
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def replay (p : Bool → Pointer → ℝ) (k : Pointer → Pointer → ℝ) :=
  ∀ i j, ∑ t, p i t * k t j = p i j

variable {k : Pointer → Pointer → ℝ} {w : ℝ}

lemma reduced_replay (h : replay (symbol w) k) (i : Bool) (j : Pointer) :
    (1-w)*k none j + w*k (some i) j = symbol w i j := by
  have a := h i j
  rw [Fintype.sum_option,Fintype.sum_bool] at a
  cases i <;> simpa [symbol] using a

lemma blank_excludes (hk : ∀ i, Law (k i)) (h : replay (symbol w) k)
    (hw : 0 < w) (hu : w < 1) (i : Bool) : k none (some i) = 0 := by
  have a := reduced_replay h (!i) (some i)
  have b : symbol w (!i) (some i) = 0 := by cases i <;> simp [symbol]
  rw [b] at a
  apply le_antisymm _ ((hk none).1 _)
  exact le_of_mul_le_mul_left (by
    rw [mul_zero]
    linarith only [a,mul_nonneg hw.le ((hk (some (!i))).1 (some i))]) (sub_pos.mpr hu)

theorem replay_identity (hk : ∀ i, Law (k i)) (h : replay (symbol w) k)
    (hw : 0 < w) (hu : w < 1) : k = pointe := by
  have h0 : k none none = 1 := by
    have e := (hk none).2
    rw [Fintype.sum_option,Fintype.sum_bool,blank_excludes hk h hw hu,
      blank_excludes hk h hw hu] at e
    simpa only [add_zero] using e
  funext i j
  cases i with
  | none =>
    cases j with
    | none => exact h0
    | some j => exact blank_excludes hk h hw hu j
  | some i =>
    have a := reduced_replay h i j
    cases j with
    | none =>
      rw [h0,symbol] at a
      change k (some i) none = 0
      exact (mul_eq_zero.mp (show w*k (some i) none = 0 by linarith only [a])).resolve_left hw.ne'
    | some j =>
      rw [blank_excludes hk h hw hu,mul_zero,zero_add,symbol] at a
      apply mul_left_cancel₀ hw.ne'
      simpa only [pointe,Option.some.injEq,mul_ite,mul_one,mul_zero] using a

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.reduced_replay
#print axioms QuantumLearning.Receiver.Decision.Sky.blank_excludes
#print axioms QuantumLearning.Receiver.Decision.Sky.replay_identity
