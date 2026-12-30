import StopBridgeTerminal
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


variable {s : State}

lemma Allowed.envelope (ht : Allowed s.time s.reserve t) (hb : s.reserve ≤ allowance m)
    (f g : State → ℝ)
    (base : ∀ r : State, r.reserve ≤ allowance m → ¬ r.active m → f r ≤ g r)
    (step : ∀ r : State, r.reserve ≤ allowance m → r.active m →
      E r.reserve.sqrt (fun i => g (r.advance i)) ≤ g r) :
    terminal m s t f ≤ g s := by
  induction t generalizing s with
  | endRun =>
    have ha : ¬ s.active m := fun h => (State.active_positive h).ne' ht.end_time
    rw [ht.terminal_inactive ha]
    exact base s hb ha
  | node d u ih =>
    by_cases ha : s.active m
    · rw [ht.terminal_active ha]
      refine le_trans (E_mono ?_) (step s hb ha)
      intro i hi
      exact ih i (s:=s.advance i) (ht.child (ht.attempts ha.2.2 hi)) ((s.advance_le i).trans hb)
    rw [ht.terminal_inactive ha]
    exact base s hb ha

def shortTime (s : State) : ℝ := if s.time < s.reserve.sqrt then 1 else 0

def exhausted (m : ℕ) (s : State) : ℝ := if s.left = 0 ∧ m < s.reserve then 1 else 0

lemma Allowed.short (ht : Allowed s.time s.reserve t) (h : Large m)
    (hb : s.reserve ≤ allowance m) : terminal m s t shortTime ≤ timeRisk m s := by
  refine ht.envelope hb _ _ ?_ (fun _ => timeRisk_step h)
  intro r hr _
  rw [shortTime]
  split
  · exact timeRisk_high h hr (by assumption)
  exact timeRisk_nonneg _ _

lemma Allowed.exhausted (ht : Allowed s.time s.reserve t) (h : Large m)
    (hb : s.reserve ≤ allowance m) : terminal m s t (exhausted m) ≤ costRisk m s := by
  refine ht.envelope hb _ _ ?_ (fun _ => costRisk_step h)
  intro r _ _
  rw [Budget.exhausted]
  split
  · rename_i h'
    exact costRisk_high h h'.1
  exact costRisk_nonneg _ _

theorem late_probabilities (h : Large m) (ht : Allowed m (allowance m) t) :
    terminal m (start m) t shortTime ≤ 8 * Real.log m / m ∧
    terminal m (start m) t (exhausted m) ≤ 32 / Real.log m :=
  ⟨(Allowed.short (s:=start m) ht h le_rfl).trans (timeRisk_initial h),
    (Allowed.exhausted (s:=start m) ht h le_rfl).trans (costRisk_initial h)⟩

#print axioms Allowed.envelope
#print axioms late_probabilities
end Budget
end QuantumLearning.StopBridge.Prices
