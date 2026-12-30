import StopBridgePhaseRatios
import StopBridgeCapLimit
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumLearning.StopBridge.Prices.Labs

open MeasurablePolicy
variable {m n : ℕ} {t : Tree} {B : Multiset ℕ} {F : Set (List ℕ)}
open CoherenceLimit
variable {L q r : ℕ}

theorem cap (q : ℕ) (hr : r < L) :
    IsGreatest (predeclared (fullSet L (q*L+r))) ((q:ℝ) * L^2 + (r:ℝ)^2) ∧
    IsGreatest (continuing (fullSet L (q*L+r)))
      (((q:ℝ)*L+r)*L - (r:ℝ) * ((L:ℝ) - r) / (q+1)) := by
  have hl : 0 < L := Nat.zero_lt_of_lt hr
  obtain ⟨t,ht⟩ := full_tree hl (q*L+r)
  obtain ⟨hs,hd⟩ := ht.exact_values hl
  rw [← StopCap.declared_eq q hr,← StopCap.stopped_eq q hr,← hs,← hd,← ht]
  exact ⟨declared t,stopped t⟩

theorem fixed_cap_achieves (hl : 0 < L) (m : ℕ) :
    gain (permutations (stock L m)) = gain (fullSet L m) := by
  obtain ⟨u,hu⟩ := stock_tree hl m
  obtain ⟨t,ht⟩ := full_tree hl m
  rw [stock_eq hu,← ht,gain_tree,gain_tree,Tree.ratio,Tree.ratio,
    (stock_exact hl hu).1,(stock_exact hl hu).2,(ht.exact_values hl).1,(ht.exact_values hl).2]

theorem cap_sup :
    IsLUB {z : ℝ | ∃ L m, 0 < L ∧ 0 < m ∧ gain (fullSet L m) = z}
      ((3 + √2) / 4) := by
  convert cap_supremum using 1
  ext x
  constructor
  · rintro ⟨l,m,hl,hm,rfl⟩
    obtain ⟨t,ht⟩ := full_tree hl m
    exact ⟨l,m,t,hl,hm,ht,by rw [← ht,gain_tree]⟩
  rintro ⟨l,m,t,hl,hm,ht,rfl⟩
  exact ⟨l,m,hl,hm,by rw [← ht,gain_tree]⟩

#print axioms cap
#print axioms fixed_cap_achieves
#print axioms cap_sup
end QuantumLearning.StopBridge.Prices.Labs
