import StopBridgeDurations

open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}

inductive Tree where
  | endRun
  | node (d : Choices) (child : ℕ → Tree)

namespace Tree

def layout : Tree → Layout ℝ
  | .endRun => .done
  | .node d c => .node d.block (fun i => layout (c (d.atIndex i)))

def stopped (t : Tree) := t.layout.value 1

def allowed : Tree → Set (List ℕ)
  | .endRun => {[]}
  | .node d c => {l | match l with
    | [] => False
    | i :: rest => i ∈ d.set ∧ rest ∈ allowed (c i)}

def declared : Tree → ℝ
  | .endRun => 0
  | .node d c => d.set.sup' d.active (fun i => (i:ℝ)^2 + declared (c i))

variable {d : Choices} {c : ℕ → Tree}

lemma stop_value : endRun.stopped = 0 := rfl

lemma optimal (t : Tree) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Physical t.layout P ∧ StopFilter.information (observe 1 P) = z} t.stopped :=
  t.layout.optimal 1

lemma nonneg (t : Tree) : 0 ≤ t.stopped := t.layout.nonnegative 1

lemma bellman (d : Choices) (c : ℕ → Tree) (hl : d.last ≤ L) :
    ∃ q : ℕ → ℝ, Weights d.set q ∧
      (node d c).stopped = reward L d.set q + ∑ i ∈ d.set, q i * (c i).stopped := by
  let C (i : ℕ) := (c i).layout
  let p := Layout.choice d.block (fun i => C (d.atIndex i)) 1
  let q := d.unload p
  have h (i : Fin d.count) : p i = q (d.atIndex i) := (d.inverse p i).symm
  refine ⟨q,d.unload_law (Layout.chosen d.block (fun i => C (d.atIndex i)) 1),?_⟩
  exact (Layout.bellman d.block (fun i => C (d.atIndex i)) 1).trans (Choices.evaluation h hl C)

lemma policy (d : Choices) (c : ℕ → Tree) (hl : d.last ≤ L) {q : ℕ → ℝ}
    (hq : Weights d.set q) :
    reward L d.set q + (∑ i ∈ d.set, q i * (c i).stopped) ≤ (node d c).stopped := by
  let C (i : ℕ) := (c i).layout
  have h (i : Fin d.count) : d.load q i = q (d.atIndex i) := by
    rw [Choices.load,Choices.point_at]
  exact (Choices.evaluation h hl C).symm.trans_le
    (Layout.upper d.block (fun i => C (d.atIndex i)) 1 (d.load_law hq))

lemma nil_forbidden : [] ∉ (node d c).allowed := by simp [allowed]

lemma cons_allowed (l : List ℕ) :
    i :: l ∈ (node d c).allowed ↔ i ∈ d.set ∧ l ∈ (c i).allowed := by
  rw [allowed]
  rfl

lemma active (t : Tree) : t.allowed.Nonempty := by
  induction t with
  | endRun => exact ⟨[],by simp [allowed]⟩
  | node d c ih =>
      obtain ⟨i,hi⟩ := d.active
      obtain ⟨l,hl⟩ := ih i
      exact ⟨i :: l,(cons_allowed l).mpr ⟨hi,hl⟩⟩

lemma positive {t : Tree} {l : List ℕ} (h : l ∈ t.allowed) : ∀ i ∈ l, 0 < i := by
  induction t generalizing l with
  | endRun => simp [allowed] at h; simp [h]
  | node d c ih =>
      cases l with
      | nil => exact (nil_forbidden h).elim
      | cons i l =>
          obtain ⟨hi,hl⟩ := (cons_allowed _).mp h
          exact List.forall_mem_cons.mpr ⟨d.positive i hi,ih i hl⟩

lemma declared_child (hi : i ∈ d.set) :
    (i:ℝ)^2 + (c i).declared ≤ (node d c).declared := by
  rw [declared]
  exact Finset.le_sup' (f:=fun i : ℕ => (i:ℝ)^2 + (c i).declared) hi

lemma declared_best (d : Choices) (c : ℕ → Tree) :
    ∃ i ∈ d.set, (node d c).declared = (i:ℝ)^2 + (c i).declared := by
  rw [declared]
  exact exists_mem_eq_sup' d.active _

end Tree

#print axioms Tree.optimal
#print axioms Tree.bellman
#print axioms Tree.policy
#print axioms Tree.active
#print axioms Tree.declared_best
end QuantumLearning.StopBridge.Prices
