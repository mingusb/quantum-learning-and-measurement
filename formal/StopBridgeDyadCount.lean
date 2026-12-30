import StopBridgeDyadSplit
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}


lemma geometric (s : Surface V f D) (v : E) (k : ℕ) :
    (∑ i ∈ range k, allInfo V f D v (2^i)) ≤ allInfo V f D v (2^k) := by
  induction k with
  | zero => rw [sum_range_zero]; exact J_nonneg s v _
  | succ k ih =>
    rw [sum_range_succ,pow_succ,mul_two]
    exact (add_le_add ih le_rfl).trans (superadditive s v _ _)

lemma path_cost (s : Surface V f D) (v : E) (n k : ℕ) :
    (∑ i ∈ range k, if start i < n then allInfo V f D v (2^i) else 0) ≤
      2 * allInfo V f D v n := by
  induction k with
  | zero =>
    rw [sum_range_zero]
    exact mul_nonneg (by norm_num) (J_nonneg s _ _)
  | succ k ih =>
    rw [sum_range_succ]
    split
    · rename_i hk
      have hm := increasing s v ((start_lt k n).mp hk)
      have hx : (∑ i ∈ range k, if start i < n then allInfo V f D v (2^i) else 0) ≤
          allInfo V f D v (2^k) := by
        refine le_trans (sum_le_sum ?_) (geometric s v k)
        intro i _
        split
        · exact le_rfl
        exact J_nonneg s v _
      linarith
    rwa [add_zero]

omit [DecidableEq A] [Nonempty A] in
lemma reach_sum (H : ∀ z, Mat (Fin (depth z) → A)) (X : Mat A) (J : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range k, reach H X (start i) * J (2^i)) =
      ∑ z, base H X z * ∑ i ∈ range k, if start i < depth z then J (2^i) else 0 := by
  simp only [reach,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  simp only [active,base,ite_mul,mul_ite,mul_zero,zero_mul]

lemma factor_nonneg (m : ℕ) : 0 ≤ factor m := by unfold factor; positivity

theorem Readout.dyadic (h : Readout V depth H) (s : Surface V f D) (v : E)
    (hl : ∀ z, depth z ≤ m) :
    earned (record H f) v ≤ factor m * ∑ z, base H (f 0) z * allInfo V f D v (depth z) := by
  refine (h.total_bound s v hl).trans ?_
  rw [reach_sum, factor, mul_comm (2:ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (path_cost s v (depth z) _) (h.nonneg s z)

#print axioms geometric
#print axioms path_cost
#print axioms Readout.dyadic
end QuantumLearning.StopBridge.Dyadic
