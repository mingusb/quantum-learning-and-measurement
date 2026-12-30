import StopCap
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Declared lengths with a fixed cap

The pathwise inequality applies regardless of which earlier outcomes
selected the lengths.  A multiset with as many copies of L as possible
and one positive remainder realizes the bound.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopCap

variable {L m q r : ℕ}

/-- Permitted lengths, with multiplicity, on one completed path. -/
def Valid (L : ℕ) (B : Multiset ℕ) : Prop := ∀ k ∈ B, 0 < k ∧ k ≤ L

def score (B : Multiset ℕ) : ℝ := (B.map (fun k : ℕ => (k : ℝ) ^ 2)).sum

def inventory (L q r : ℕ) : Multiset ℕ :=
  if r = 0 then Multiset.replicate q L else r ::ₘ Multiset.replicate q L

theorem inventory_valid (q : ℕ) (hr : r < L) : Valid L (inventory L q r) := by
  have hL := Nat.zero_lt_of_lt hr
  intro k hk
  unfold inventory at hk
  split at hk
  · have he := (Multiset.mem_replicate.mp hk).2
    exact he.symm ▸ ⟨hL, le_rfl⟩
  next h =>
    rcases Multiset.mem_cons.mp hk with rfl | he
    · exact ⟨Nat.pos_of_ne_zero h, hr.le⟩
    rw [(Multiset.mem_replicate.mp he).2]
    exact ⟨hL, le_rfl⟩

theorem inventory_sum (L q r : ℕ) : (inventory L q r).sum = q * L + r := by
  unfold inventory
  split
  next h => simp [h]
  next => simp [Nat.add_comm]

theorem inventory_score (q : ℕ) (hr : r < L) :
    score (inventory L q r) = declared L (q * L + r) := by
  rw [declared_eq q hr]
  unfold score inventory
  split
  next h => simp [h]
  next => simp [add_comm]

theorem path_le (hL : 0 < L) (B : Multiset ℕ) (hv : Valid L B) :
    score B ≤ declared L B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp [score, declared_zero]
  | cons k B ih =>
    have hk := (hv k (Multiset.mem_cons.mpr (Or.inl rfl))).2
    have ht : Valid L B := fun i hi => hv i (Multiset.mem_cons.mpr (Or.inr hi))
    have hs := declared_step hL hk (Nat.le_add_right k B.sum)
    rw [Nat.add_sub_cancel_left] at hs
    rw [score, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    exact (add_le_add_right (ih ht) _).trans hs

theorem declared_optimum (hL : 0 < L) (m : ℕ) :
    IsGreatest {v | ∃ B : Multiset ℕ, Valid L B ∧ B.sum = m ∧ score B = v}
      (declared L m) := by
  constructor
  · rw [← decompose L m]
    exact ⟨inventory L (m / L) (m % L), inventory_valid _ (Nat.mod_lt m hL),
      inventory_sum _ _ _, inventory_score _ (Nat.mod_lt m hL)⟩
  · rintro _ ⟨B, hv, rfl, rfl⟩
    exact path_le hL B hv

/-- No gain from mixing path scores by any finite distribution of histories. -/
theorem declared_expectation {ι : Type*} (s : Finset ι) (p : ι → ℝ) (B : ι → Multiset ℕ)
    (hL : 0 < L) (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (hv : ∀ i ∈ s, Valid L (B i)) (hb : ∀ i ∈ s, (B i).sum = m) :
    ∑ i ∈ s, p i * score (B i) ≤ declared L m := by
  calc
    _ ≤ ∑ i ∈ s, p i * declared L m := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi)
      simpa only [hb i hi] using path_le hL (B i) (hv i hi)
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

#print axioms inventory_valid
#print axioms inventory_sum
#print axioms inventory_score
#print axioms path_le
#print axioms declared_optimum
#print axioms declared_expectation

end QuantumLearning.StopCap
