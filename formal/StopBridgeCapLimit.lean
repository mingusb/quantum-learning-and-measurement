import StopBridgeCapUnique
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace CoherenceLimit
open Budget
variable {d : Choices} {u : ℕ → Tree} {w : ℕ → ℝ} {v : ℝ}


def gains : Set ℝ := {x | ∃ (L m : ℕ) (t : Tree), 0 < L ∧ 0 < m ∧ Full L m t ∧ t.ratio = x}

lemma Full.ratio (h : Full L m t) (hl : 0 < L) :
    t.ratio = StopCap.stopped L m / StopCap.declared L m := by
  rw [Tree.ratio,(h.exact_values hl).1,(h.exact_values hl).2]

lemma ratio_member (hl : 0 < L) (hm : 0 < m) :
    StopCap.stopped L m / StopCap.declared L m ∈ gains := by
  obtain ⟨t,h⟩ := full_tree hl m
  exact ⟨L,m,t,hl,hm,h,h.ratio hl⟩

lemma gain_bound : (3 + √2) / 4 ∈ upperBounds gains := by
  rintro _ ⟨L,m,t,hl,hm,h,rfl⟩
  have hp := (Nat.cast_pos.mpr hm).trans_le h.whole.declared
  rw [Tree.ratio,div_le_iff₀ hp,(h.exact_values hl).1,(h.exact_values hl).2]
  exact StopCap.gain_bound hl

open Filter

theorem cap_supremum : IsLUB gains ((3 + √2) / 4) := by
  refine ⟨gain_bound,fun x hx => le_of_tendsto StopCap.gain_limit ?_⟩
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact hx (ratio_member hL (show 0 < StopCap.exampleBudget L by
    unfold StopCap.exampleBudget
    omega))

theorem capped_exact (hl : 0 < L) (m : ℕ) :
    ∃ (t u : Tree) (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Full L m t ∧ Stock (stock L m) u ∧ u.allowed ⊆ t.allowed ∧
      (control L).Runs u m P ∧ QubitTree u.layout P ∧ Physical u.layout P ∧
      t.declared = StopCap.declared L m ∧
      StopFilter.information (observe 1 P) = t.stopped ∧
      t.stopped = StopCap.stopped L m := by
  obtain ⟨t,ht⟩ := full_tree hl m
  obtain ⟨u,hu⟩ := stock_tree hl m
  obtain ⟨Ω,f,P,_,hr,hq,hp,_,he,_⟩ := optimal_filter hl hu
  obtain ⟨hs,hd⟩ := ht.exact_values hl
  exact ⟨t,u,Ω,f,P,ht,hu,ht.contains (stock_whole hu) (stock_bounded hl hu),hr,hq,hp,
    hd,he.trans hs.symm,hs⟩

#print axioms cap_supremum
#print axioms capped_exact
end CoherenceLimit
end QuantumLearning.StopBridge.Prices
