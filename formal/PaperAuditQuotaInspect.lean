import GateTetraChance

/-!
# Testing a random subset after all answers have been given
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D : Type*} [DecidableEq D] {n : ℕ}

def misses (g x : Fin n → D) : ℕ :=
  (univ.filter (fun i => g i ≠ x i)).card

/-- Each answer is inspected after the guesses have been made. -/
def avoids (g x : Fin n → D) (b : Fin n → Bool) : Prop :=
  ∀ i, b i = true → g i = x i

instance (g x : Fin n → D) (b : Fin n → Bool) : Decidable (avoids g x b) := by
  unfold avoids
  infer_instance

def ticket (v : ℝ) (b : Bool) : ℝ := if b then 1-v else v

theorem tickets (n : ℕ) (v : ℝ) :
    (∑ b : Fin n → Bool, ∏ i, ticket v (b i)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ b => ticket v b)]
  simp [ticket]

theorem inspect (g x : Fin n → D) (v : ℝ) :
    (∑ b : Fin n → Bool, if avoids g x b then ∏ i, ticket v (b i) else 0) =
      v ^ misses g x := by
  let w (i : Fin n) (b : Bool) := if b = true → g i = x i then ticket v b else 0
  have hl (b : Fin n → Bool) :
      (if avoids g x b then ∏ i, ticket v (b i) else 0) = ∏ i, w i (b i) := by
    by_cases h : avoids g x b
    · rw [ite_eq_left h]
      exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
    · rw [ite_eq_right h]
      unfold avoids at h
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (show w i (b i) = 0 from ite_eq_right hi)).symm
  simp_rw [hl]
  rw [← Fintype.prod_sum w, misses, ← prod_const, prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : g i = x i <;> simp [w,ticket,h]

#print axioms tickets
#print axioms inspect
end QuantumLearning.PaperAudit.Quota
