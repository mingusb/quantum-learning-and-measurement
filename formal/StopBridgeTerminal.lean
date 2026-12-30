import StopBridgeInitialLoss
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


open scoped Classical in
def stopState (m : ℕ) : State → List ℕ → State
  | s, [] => s
  | s, i :: l => if s.active m then stopState m (s.advance i) l else s

lemma stopState_inactive {s : State} (ha : ¬ s.active m) (l : List ℕ) :
    stopState m s l = s := by
  cases l <;> simp [stopState,ha]

def terminal (m : ℕ) (s : State) (t : Tree) (f : State → ℝ) :=
  (funded m).evaluate t s (fun l => f (stopState m s l))

variable {s : State} {d : Choices} {u : ℕ → Tree}

theorem terminal_records {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ}
    (hp : (funded m).Runs t s P) :
    ∃ record : Ω → List ℕ, (∀ z, record z ∈ t.allowed) ∧
      ∀ f : State → ℝ, ∑ z, P z 0 * f (stopState m s (record z)) = terminal m s t f := by
  obtain ⟨record,hr,he⟩ := hp.decode
  exact ⟨record,hr,fun f => he (fun l => f (stopState m s l))⟩

lemma Allowed.terminal_inactive (h : Allowed s.time s.reserve t) (ha : ¬ s.active m)
    (f : State → ℝ) : terminal m s t f = f s := by
  obtain ⟨_,_,_,hp⟩ := Policy.realizes (h.valid m)
  obtain ⟨record,_,he⟩ := terminal_records hp
  rw [← he]
  simp only [stopState_inactive ha,← sum_mul,hp.qubit.law.total,one_mul]

lemma Allowed.terminal_active (h : Allowed s.time s.reserve (.node d u)) (ha : s.active m)
    (f : State → ℝ) :
    terminal m s (.node d u) f =
      E s.reserve.sqrt (fun i => terminal m (s.advance i) (u i) f) := by
  have hr : (funded m).rule s d =
      includeOnly (durations s.reserve.sqrt) (mass s.reserve.sqrt 0) :=
    ite_eq_left ha
  unfold terminal
  rw [Policy.evaluate,hr,include_sum (h.attempts ha.2.2)]
  simp only [stopState,ite_eq_left ha]
  rfl

lemma State.active_positive (ha : s.active m) : 0 < s.time :=
  (Nat.sqrt_pos.mpr ((Nat.zero_le m).trans_lt ha.2.1)).trans_le ha.2.2

lemma Allowed.active_node (h : Allowed s.time s.reserve t) (ha : s.active m) :
    ∃ d u, t = .node d u := by
  cases t with
  | endRun => exact ((State.active_positive ha).ne' h.end_time).elim
  | node d u => exact ⟨d,u,rfl⟩

lemma State.advance_le (s : State) (i : ℕ) : (s.advance i).reserve ≤ s.reserve :=
  Nat.sub_le _ _

lemma State.advance_left (ha : s.active m) (i : ℕ) : (s.advance i).left < s.left :=
  Nat.sub_lt ha.1 Nat.one_pos

#print axioms terminal_records
#print axioms Allowed.terminal_active
#print axioms Allowed.terminal_inactive
end Budget
end QuantumLearning.StopBridge.Prices
