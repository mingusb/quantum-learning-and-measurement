import StopBridgePhaseCap
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumLearning.StopBridge.Prices.Labs

open MeasurablePolicy
variable {m n : ℕ} {t : Tree} {B : Multiset ℕ} {F : Set (List ℕ)}
variable {L a b : ℕ}

theorem prescribed (hp : Positive B) (hc : Cap B L) :
    IsGreatest (predeclared (permutations B))
      (∑ j ∈ range L, (2*(j:ℝ) + 1) * levels B j) ∧
    ∃ J : ℝ, IsGreatest (continuing (permutations B)) J ∧
      max (max (√(energy B)) (totalRoot L B - 2*L))
        (√(2/3) * totalRoot L B) ≤ √J ∧ √J ≤ totalRoot L B := by
  obtain ⟨t,ht⟩ := hp.tree
  rw [stock_eq ht,hc.moments.2,← ht.fixed_cost]
  obtain ⟨ha,hb,hu⟩ := ht.inventory hc
  refine ⟨declared t,t.stopped,stopped t,max_le (max_le ?_ ?_) ?_,?_⟩
  · rw [ht.fixed_cost]
    exact Real.sqrt_le_sqrt ht.cost
  · linarith only [ha,Nat.cast_nonneg (α:=ℝ) L]
  · have h := Real.sqrt_le_sqrt hb
    rwa [Real.sqrt_mul (by norm_num),Real.sqrt_sq (totalRoot_nonneg _ _)] at h
  exact (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq (totalRoot_nonneg _ _))

theorem unequal (hp : Positive B) (hc : Cap B L) (ha : a ∈ B) (hb : b ∈ B)
    (hab : a < b) :
    sSup (predeclared (permutations B)) < sSup (continuing (permutations B)) ∧
    sSup (continuing (permutations B)) < totalRoot L B ^ 2 ∧
    energy B + a * ((b:ℝ)-a)/2 ≤ sSup (continuing (permutations B)) := by
  obtain ⟨t,ht⟩ := hp.tree
  rw [stock_eq ht,(declared t).csSup_eq,(stopped t).csSup_eq]
  exact ⟨ht.strict_gain ha hb hab,ht.strict hc ha hb hab,ht.pair_gain ha hb hab⟩

#print axioms prescribed
#print axioms unequal
end QuantumLearning.StopBridge.Prices.Labs
