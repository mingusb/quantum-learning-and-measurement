import StopHullStack

/-!
# The hull of a sorted input prefix

Positive endpoints enter a last-in-first-out stack. Zero-width alternatives
will be handled separately. Keeping the original indices preserves the
continuation chosen in each tie.
-/

namespace QuantumLearning.StopHull

variable {K : Type*} [Field K] [LinearOrder K]
  {A B : ℕ → K} {i j n : ℕ} {xs : List ℕ}

def hull (A B : ℕ → K) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let prev := hull A B n
    if 0 < A (n + 1) then push A B (n + 1) prev else prev

def tipWidth (A : ℕ → K) : List ℕ → K
  | [] => 0
  | j :: _ => A j

structure Hull (A B : ℕ → K) (n : ℕ) (xs : List ℕ) : Prop where
  proper : Proper A B xs
  indices : ∀ i ∈ xs, 0 < i ∧ i ≤ n
  covers : ∀ i, 0 < i → i ≤ n → 0 < A i → Supports A B xs i
  last : tipWidth A xs = A n

variable [IsStrictOrderedRing K]

theorem hull_spec (h₀ : A 0 = 0) (ha : Monotone A) (B : ℕ → K) (n : ℕ) :
    Hull A B n (hull A B n) := by
  induction n with
  | zero =>
    exact ⟨trivial, by simp [hull], fun i hi hn => False.elim ((not_lt.mpr hn) hi), h₀.symm⟩
  | succ n ih =>
    rw [hull]
    dsimp only
    split
    next h =>
      have hp := push_spec ih.proper (Nat.succ_pos n) h
        (fun i hi => ⟨Nat.lt_succ_of_le (ih.indices i hi).2,
          ha ((ih.indices i hi).2.trans (Nat.le_succ n))⟩)
      refine ⟨hp.proper, ?_, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp (hp.subset i hi) with rfl | he
        · exact ⟨Nat.succ_pos n, le_rfl⟩
        exact ⟨(ih.indices _ he).1, Nat.le_succ_of_le (ih.indices _ he).2⟩
      · intro i hi hn hv
        rcases hn.eq_or_lt with he | he
        · subst i
          exact hp.covers _ List.mem_cons_self
        exact (ih.covers i hi (Nat.le_of_lt_succ he) hv).trans
          (fun j hj => hp.covers j (List.mem_cons_of_mem _ hj))
      · obtain ⟨j, rest, he, hw⟩ := hp.tip
        rw [he,tipWidth,hw]
    next h =>
      refine ⟨ih.proper, fun i hi => ⟨(ih.indices i hi).1, Nat.le_succ_of_le (ih.indices i hi).2⟩,
        ?_, ?_⟩
      · intro i hi hn hv
        exact False.elim (h (hv.trans_le (ha hn)))
      · rw [ih.last]
        exact le_antisymm (ha (Nat.le_succ _))
          ((not_lt.mp h).trans (h₀.symm.trans_le (ha (Nat.zero_le n))))

/-- Number of push invocations, including recursive calls after a pop. -/
def visits (A B : ℕ → K) (k : ℕ) : List ℕ → ℕ
  | [] => 1
  | j :: rest =>
    if A j = A k then
      if B k ≤ B j then 1 else visits A B k rest + 1
    else if Rises A B j (edge A B j k) rest then 1
    else visits A B k rest + 1

def buildVisits (A B : ℕ → K) : ℕ → ℕ
  | 0 => 0
  | n + 1 => buildVisits A B n +
      if 0 < A (n + 1) then visits A B (n + 1) (hull A B n) else 0

omit [IsStrictOrderedRing K] in
theorem push_cost (A B : ℕ → K) (k : ℕ) (xs : List ℕ) :
    visits A B k xs + (push A B k xs).length ≤ xs.length + 2 := by
  induction xs with
  | nil => simp [visits,push]
  | cons j xs ih =>
    rw [visits, push]
    split_ifs <;> simp only [List.length_cons] <;> omega

omit [IsStrictOrderedRing K] in
theorem build_cost (A B : ℕ → K) (n : ℕ) :
    buildVisits A B n + (hull A B n).length ≤ 2 * n := by
  induction n with
  | zero => simp [buildVisits,hull]
  | succ n ih =>
    have hh := push_cost A B (n + 1) (hull A B n)
    rw [buildVisits,hull]
    dsimp only
    split_ifs <;> omega

#print axioms hull_spec
#print axioms push_cost
#print axioms build_cost

end QuantumLearning.StopHull
