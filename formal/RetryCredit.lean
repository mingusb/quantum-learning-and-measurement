import RetryList

/-! # Passing without exceeding the reserve

The extra integer d is the number of mistakes already made. It is used
only in the proof. No instruction in visit has d as an input.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker

def credit (L : List Trial) (d m r : ℕ) := count L
  (fun i j => if d+i ≤ m ∧ j ≤ r then 1 else 0)

lemma credit_start (L : List Trial) (m r : ℕ) :
    credit L 0 m r = success L m r := by unfold credit success win; simp

lemma credit_step (P : Trial) (L : List Trial) (d m r : ℕ) :
    credit (P::L) d m r =
      mixFour P (credit L d m r) (credit L (d+1) m r)
        (if r=0 then 0 else credit L d m (r-1))
        (if r=0 then 0 else credit L (d+1) m (r-1)) := by
  have he (i : ℕ) : d+(i+1) = (d+1)+i := by omega
  unfold credit
  rw [count]
  cases r with
  | zero =>
    congr 1
    · congr 1
      funext i j
      rw [he]
    · simp [count_const]
    · simp [count_const]
  | succ r =>
    congr 1
    · congr 1
      funext i j
      rw [he]
    · simp
    · simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
      congr 1
      funext i j
      rw [he]
      simp

def nextPay (g : Label) (L : List Trial) (d m r : ℕ) : Reply → ℝ :=
  bins g (credit L d m r) (credit L (d+1) m r)
    (if r=0 then 0 else credit L d m (r-1))
    (if r=0 then 0 else credit L (d+1) m (r-1))

lemma next_formula (g : Label) (L : List Trial) (d m r : ℕ) (a : Reply) :
    nextPay g L d m r a =
      if a.1 = true ∧ r=0 then 0
      else credit L (d + if a.2 = g then 0 else 1) m (remains r a) := by
  rcases a with ⟨b,j⟩
  cases b <;> by_cases hj : j=g <;> simp [nextPay,bins,hj,remains]

variable {n : ℕ} {J : Type} [Fintype J] (F : Substitution n J) (z : Answers n)
  {k : ℝ} (hk : w k < x)

lemma one_credit (i : Fin n) (L : List Trial) (d m r : ℕ) :
    credit (singleTrial F z hk i :: L) d m r =
    Circuit.val F noise z (probe hk i (decide (0<r))) seed (nextPay (z i) L d m r) := by
  rw [credit_step,singleTrial,← bins_eval]
  change Circuit.val F noise z (probe hk i true) seed (nextPay (z i) L d m r) = _
  by_cases h : r=0
  · subst r
    symm
    apply probe_zero
    intro j
    simp [next_formula]
  simp [Nat.pos_of_ne_zero h]

theorem visit_credit (L : List (Fin n)) (hL : L.Nodup) (g : Answers n) (m r : ℕ) :
    credit (allTrials F z hk L) (recorded L g z) m r ≤
      Circuit.val F noise z (visit hk L r g) seed (scoreAt m z) := by
  induction L generalizing g r with
  | nil =>
    simp [allTrials,credit,count,visit,Circuit.val,seed_one,scoreAt,final_errors]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hL
    change credit (singleTrial F z hk i :: allTrials F z hk L) _ _ _ ≤ _
    rw [visit,Circuit.val_bind,one_credit]
    apply Circuit.val_mono _ _ noise_range
    intro a
    rw [next_formula]
    split
    · apply (Circuit.val_range _ _ noise_range _ _ _).1
      intro u
      unfold scoreAt
      split <;> simp
    have ht := ih hL (Function.update g i a.2) (remains r a)
    rw [add_error g z hi] at ht
    exact ht

theorem read_credit (m r : ℕ) :
    success (allTrials F z hk (List.finRange n)) m r ≤
      Circuit.val F noise z (readList hk n r) seed (scoreAt m z) := by
  have h := visit_credit F z hk _ (List.nodup_finRange n) (fun _ => 0) m r
  rw [no_errors,credit_start] at h
  exact h

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.credit_step
#print axioms QuantumLearning.GateTetra.Retry.visit_credit
#print axioms QuantumLearning.GateTetra.Retry.read_credit
