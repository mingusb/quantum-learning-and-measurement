import StopBridgeHardBudget
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


structure State where
  time : ℕ
  reserve : ℕ
  left : ℕ

def State.active (m : ℕ) (s : State) :=
  0 < s.left ∧ m < s.reserve ∧ s.reserve.sqrt ≤ s.time

def State.advance (s : State) (i : ℕ) : State :=
  ⟨s.time - i,s.reserve - charge i,s.left - 1⟩

open scoped Classical in
def funded (m : ℕ) : Policy State where
  rule s _ := if s.active m then
    includeOnly (durations s.reserve.sqrt) (mass s.reserve.sqrt 0) else spike 1
  next s i := s.advance i

variable {s : State} {d : Choices} {u : ℕ → Tree}

lemma Allowed.valid (h : Allowed s.time s.reserve t) (m : ℕ) :
    (funded m).valid t s := by
  induction t generalizing s with
  | endRun => exact True.intro
  | node d u ih =>
    rw [Policy.valid]
    refine ⟨?_,fun i hi => ih i (s:=s.advance i) (h.child hi)⟩
    by_cases ha : s.active m
    · simp only [funded,ite_eq_left ha]
      exact (mass_law (Nat.sqrt_pos.mpr ((Nat.zero_le m).trans_lt ha.2.1)) le_rfl).includeOnly
        (h.attempts ha.2.2)
    simp only [funded,ite_eq_right ha]
    exact spike_weights h.ones

lemma Allowed.advance (h : Allowed s.time s.reserve (.node d u)) (ha : s.active m) :
    (funded m).value (.node d u) s = shifted s.reserve.sqrt 0 ^ 2 +
      E s.reserve.sqrt (fun i => (funded m).value (u i) (s.advance i)) := by
  have hh := h.attempts ha.2.2
  have hs : s.reserve.sqrt ≤ d.last := by
    have hp := Nat.sqrt_pos.mpr ((Nat.zero_le m).trans_lt ha.2.1)
    exact d.le_last (hh (durations_iff.mpr ⟨hp,le_rfl⟩))
  have hr : (funded m).rule s d =
      includeOnly (durations s.reserve.sqrt) (mass s.reserve.sqrt 0) :=
    ite_eq_left ha
  rw [Policy.value,hr,reward_include hh,include_sum hh,
    reward_extend (fun _ hi => (durations_iff.mp hi).2) _ hs,ideal_information]
  rfl

lemma Allowed.finish (h : Allowed s.time s.reserve (.node d u)) (ha : ¬ s.active m) :
    (funded m).value (.node d u) s = 1 + (funded m).value (u 1) (s.advance 1) := by
  have hr : (funded m).rule s d = spike 1 := ite_eq_right ha
  rw [Policy.value,hr,spike_reward h.ones (d.le_last h.ones),spike_test h.ones,Nat.cast_one,one_pow]
  rfl

lemma Allowed.nonneg (h : Allowed s.time s.reserve t) (m : ℕ) :
    0 ≤ (funded m).value t s := by
  obtain ⟨_,_,_,hp⟩ := Policy.realizes (h.valid m)
  rw [← hp.information,(hp.qubit.law.smooth 1).information]
  exact sum_nonneg fun i _ => div_nonneg (sq_nonneg _) ((hp.qubit.law.smooth 1).nonneg i _)

#print axioms Allowed.valid
#print axioms Allowed.advance
#print axioms Allowed.finish
end Budget
end QuantumLearning.StopBridge.Prices
