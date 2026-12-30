import RetrySingle

/-! # The list protocol and the remaining call allowance

The control knows the tentative answers and the number of extra calls
left. It does not know how many of its tentative answers are wrong.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker

variable {n : ℕ} {k : ℝ} (hk : w k < x)

def visit : List (Fin n) → ℕ → Answers n → Circuit n (Answers n)
  | [], _, g => .reply g
  | i::L, r, g => Circuit.bind (fun a =>
      visit L (remains r a) (Function.update g i a.2))
      (probe hk i (decide (0 < r)))

def readList (n r : ℕ) : Circuit n (Answers n) :=
  visit hk (List.finRange n) r (fun _ => 0)

theorem visit_fits (L : List (Fin n)) (r : ℕ) (g : Answers n) :
    Circuit.fits emptyHold (visit hk L r g) (2*L.length+r) := by
  induction L generalizing r g with
  | nil => exact Nat.zero_le _
  | cons i L ih =>
    rw [visit,List.length_cons,show 2*(L.length+1)+r = 2+2*L.length+r by omega]
    exact Circuit.fits_bind _ _ _ _ (probe_budget hk i r (2*L.length)) (fun a => ih _ _)

theorem read_fits (n r : ℕ) :
    Circuit.fits emptyHold (readList hk n r) (2*n+r) := by
  simpa only [readList,List.length_finRange] using visit_fits hk (List.finRange n) r (fun _ => 0)

def recorded (L : List (Fin n)) (g z : Answers n) : ℕ :=
  ∑ j : Fin n, if j ∈ L then 0 else if g j = z j then 0 else 1

lemma final_errors (g z : Answers n) : recorded [] g z = errors g z := by
  rw [recorded,errors,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hh : g i = z i <;> simp [hh]

lemma no_errors (g z : Answers n) : recorded (List.finRange n) g z = 0 := by
  simp [recorded]

lemma add_error {L : List (Fin n)} (g z : Answers n) {i : Fin n}
    (hi : i ∉ L) (a : Label) :
    recorded L (Function.update g i a) z =
      recorded (i::L) g z + (if a = z i then 0 else 1) := by
  unfold recorded
  have eq (j : Fin n) :
      (if j ∈ L then 0 else if Function.update g i a j = z j then 0 else 1 : ℕ) =
      (if j ∈ i::L then 0 else if g j = z j then 0 else 1 : ℕ) +
      (if j=i then (if a = z i then 0 else 1) else 0) := by
    by_cases h : j = i
    · subst j
      simp [hi]
    simp [h]
  simp_rw [eq]
  rw [Finset.sum_add_distrib]
  simp

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.visit_fits
#print axioms QuantumLearning.GateTetra.Retry.read_fits
#print axioms QuantumLearning.GateTetra.Retry.add_error
#print axioms QuantumLearning.GateTetra.Retry.final_errors
