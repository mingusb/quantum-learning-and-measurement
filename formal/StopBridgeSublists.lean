import StopBridgeFamilies

open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}

variable {D E : Finset ℕ} {q : ℕ → ℝ}

def includeOnly (D : Finset ℕ) (q : ℕ → ℝ) (i : ℕ) := if i ∈ D then q i else 0

lemma include_sum (h : D ⊆ E) (q f : ℕ → ℝ) :
    ∑ i ∈ E, includeOnly D q i * f i = ∑ i ∈ D, q i * f i := by
  have he := sum_subset h (f:=fun i => includeOnly D q i * f i)
    (fun i _ hi => by simp [includeOnly,hi])
  rw [← he]
  exact sum_congr rfl fun i hi => by simp [includeOnly,hi]

lemma Weights.includeOnly (hq : Weights D q) (h : D ⊆ E) :
    Weights E (Prices.includeOnly D q) := by
  constructor
  · intro i _
    unfold Prices.includeOnly
    split
    · exact hq.nonneg i (by assumption)
    exact le_rfl
  simpa only [mul_one,hq.mass] using include_sum h q (fun _ => 1)

lemma reward_include (h : D ⊆ E) (q : ℕ → ℝ) (L : ℕ) :
    reward L E (includeOnly D q) = reward L D q := by
  have he (j : ℕ) : reach E (includeOnly D q) j = reach D q j := by
    simpa only [reach,mul_ite,mul_one,mul_zero] using
      include_sum h q (fun i => if j < i then 1 else 0)
  simp only [reward,spanSum,he]

namespace Tree

variable {d e : Choices} {c b : ℕ → Tree}

lemma play (d : Choices) (c : ℕ → Tree) (hl : d.last ≤ L)
    (h : D ⊆ d.set) (hq : Weights D q) :
    reward L D q + (∑ i ∈ D, q i * (c i).stopped) ≤ (node d c).stopped := by
  have hh := policy d c hl (hq.includeOnly h)
  rwa [reward_include h,include_sum h q (fun i => (c i).stopped)] at hh

lemma head_inclusion (ht : (node d c).allowed ⊆ (node e b).allowed) :
    d.set ⊆ e.set ∧ ∀ i ∈ d.set, (c i).allowed ⊆ (b i).allowed := by
  refine ⟨?_,fun i hi l hl => ((cons_allowed l).mp
    (ht ((cons_allowed l).mpr ⟨hi,hl⟩))).2⟩
  intro i hi
  obtain ⟨l,hl⟩ := (c i).active
  exact ((cons_allowed l).mp (ht ((cons_allowed l).mpr ⟨hi,hl⟩))).1

theorem mono {t u : Tree} (h : t.allowed ⊆ u.allowed) : t.stopped ≤ u.stopped := by
  induction t generalizing u with
  | endRun => exact u.nonneg
  | node d c ih =>
    cases u with
    | endRun =>
        obtain ⟨i,hi⟩ := d.active
        obtain ⟨l,hl⟩ := (c i).active
        have he := h ((cons_allowed l).mpr ⟨hi,hl⟩)
        simp [allowed] at he
    | node e b =>
        obtain ⟨he,hc⟩ := head_inclusion h
        obtain ⟨q,hq,hh⟩ := bellman d c (e.le_last (he d.last_mem))
        rw [hh]
        exact le_trans (add_le_add le_rfl (sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (ih i (hc i hi)) (hq.nonneg i hi)))
          (play e b le_rfl he hq)

lemma same {t u : Tree} (h : t.allowed = u.allowed) : t.stopped = u.stopped :=
  le_antisymm (mono h.subset) (mono h.symm.subset)

def cost (l : List ℕ) : ℝ := (l.map (fun i : ℕ => (i:ℝ)^2)).sum

lemma cost_cons (i : ℕ) (l : List ℕ) : cost (i :: l) = (i:ℝ)^2 + cost l := by
  simp [cost]

theorem declared_max (t : Tree) :
    IsGreatest (cost '' t.allowed) t.declared := by
  induction t with
  | endRun => simp [declared,allowed,cost]
  | node d c ih =>
    constructor
    · obtain ⟨i,hi,he⟩ := declared_best d c
      obtain ⟨l,hl,hc⟩ := (ih i).1
      exact ⟨i :: l,(cons_allowed _).mpr ⟨hi,hl⟩,by rw [cost_cons,hc,he]⟩
    · rintro _ ⟨l,hl,rfl⟩
      cases l with
      | nil => exact (nil_forbidden hl).elim
      | cons i l =>
          obtain ⟨hi,h⟩ := (cons_allowed _).mp hl
          rw [cost_cons]
          exact (add_le_add le_rfl ((ih i).2 ⟨_,h,rfl⟩)).trans (declared_child hi)

end Tree

#print axioms Tree.play
#print axioms Tree.mono
#print axioms Tree.declared_max
end QuantumLearning.StopBridge.Prices
