import StopBridgeAllPrice
import StopCapTree
import StopCapRatio
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace CoherenceLimit
open Budget
variable {d : Choices} {u : ℕ → Tree} {w : ℕ → ℝ} {v : ℝ}


lemma subset_of_last (h : d.last ≤ L) : d.set ⊆ durations L :=
  fun i hi => durations_iff.mpr ⟨d.positive i hi,(d.le_last hi).trans h⟩

def extend (d : Choices) (q : ℕ → ℝ) := shiftLaw (includeOnly d.set q)

lemma extend_support (h : 0 < extend d q j) : j+1 ∈ d.set := by
  by_contra he
  simp [extend,shiftLaw,includeOnly,he] at h

lemma extend_law (h : d.last ≤ L) (hq : Weights d.set q) : IsLaw L (extend d q) :=
  shift_law (hq.includeOnly (subset_of_last h))

lemma extend_feasible (h : d.last ≤ L) (hq : Weights d.set q)
    (ht : Tree.Whole m (.node d u)) : StopCap.Feasible L m (extend d q) :=
  ⟨extend_law h hq,fun _ _ hp => (ht.child (extend_support hp)).1⟩

lemma extend_reward (h : d.last ≤ L) (q : ℕ → ℝ) :
    StopCap.reward L (extend d q) = reward L d.set q := by
  rw [← reward_include (subset_of_last h) q L]
  simp only [reward,spanSum,StopCap.reward,extend,shift_tail]

lemma extend_sum (h : d.last ≤ L) (q f : ℕ → ℝ) :
    ∑ j ∈ range L, extend d q j * f (j+1) = ∑ i ∈ d.set, q i * f i := by
  rw [← include_sum (subset_of_last h) q f,duration_sum]
  rfl

theorem earns (ht : Tree.Whole m t) (hc : Tree.Bounded L t) :
    StopCap.Earns L m t.stopped := by
  induction t generalizing m with
  | endRun =>
    have he : m = 0 := (ht [] (by simp [Tree.allowed])).symm
    rw [he,Tree.stop_value]
    exact .done
  | node d u ih =>
    obtain ⟨q,hq,he⟩ := Tree.bellman d u hc.last
    rw [he,← extend_reward hc.last,← extend_sum hc.last q (fun i => (u i).stopped)]
    refine .block (continuation:=fun j => (u (j+1)).stopped)
      (extend_feasible hc.last hq ht) ?_
    intro j _ hp
    have hi := extend_support hp
    exact ih _ (ht.child hi).2 (hc.child hi)

theorem cap_upper (ht : Tree.Whole m t) (hc : Tree.Bounded L t) :
    t.stopped ≤ StopCap.stopped L m := (earns ht hc).le

theorem declared_upper (hl : 0 < L) (ht : Tree.Whole m t) (hc : Tree.Bounded L t) :
    t.declared ≤ StopCap.declared L m := by
  obtain ⟨l,hh,he⟩ := t.declared_max.1
  have hv : StopCap.Valid L l := fun i hi =>
    ⟨Tree.positive hh i (Multiset.mem_coe.mp hi),hc l hh i (Multiset.mem_coe.mp hi)⟩
  rw [← he,← energy_list,← ht l hh,← Multiset.sum_coe]
  exact StopCap.path_le hl _ hv

#print axioms earns
#print axioms cap_upper
#print axioms declared_upper
end CoherenceLimit
end QuantumLearning.StopBridge.Prices
