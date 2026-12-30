import PaperAuditMProcessPattern
import PaperAuditQuotaBinomial

/-!
# The binomial count for process instruments

The law holds for every one-copy test, including one that always succeeds
or always fails. There is no division by the error probability.
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)} {A F : L → Mat D}

open QuantumLearning.PaperAudit
variable [DecidableEq L]

/-- Sum over error sets, then group the sets by their cardinality. -/
theorem copies_law (ha : source V A) (hf : test V F) (n : ℕ) (f : ℕ → ℝ) :
    expected A (copies (n := n) F) f =
      ∑ j ∈ range (n+1), f j * Quota.mass n (1 - score A F) j := by
  let w (g k : Fin n → L) := rp (copies F g) (copies A k)
  let E (g k : Fin n → L) := univ.filter (fun i => g i ≠ k i)
  let T := (univ : Finset (Fin n)).powerset
  let h (j : ℕ) := f j * ((1 - score A F)^j * score A F^(n-j))
  have hi (g k : Fin n → L) :
      f (errors g k) * w g k = ∑ S ∈ T, f S.card * (if E g k = S then w g k else 0) := by
    have he : E g k ∈ T := mem_powerset.mpr (subset_univ _)
    simp only [mul_ite,mul_zero,sum_ite_eq,he,ite_true]
    rfl
  change (∑ g : Fin n → L, ∑ k : Fin n → L, f (errors g k) * w g k) = _
  simp_rw [hi]
  simp_rw [sum_comm (t := T)]
  calc
    _ = ∑ S ∈ T, h S.card := by
      refine sum_congr rfl fun S _ => ?_
      simp_rw [←mul_sum]
      exact congrArg (fun z => f S.card * z) (copies_pattern ha hf S)
    _ = _ := by
      unfold T
      rw [sum_powerset,card_univ,Fintype.card_fin]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_powersetCard j _ h,card_univ,Fintype.card_fin,nsmul_eq_mul,Quota.mass,
        sub_sub_cancel]
      unfold h
      ring

/-- Counts above the list length have zero mass. -/
theorem copies_mass (ha : source V A) (hf : test V F) (n j : ℕ) :
    expected A (copies (n := n) F) (fun k => if k = j then 1 else 0) =
      Quota.mass n (1 - score A F) j := by
  rw [copies_law ha hf]
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_range]
  split
  · rfl
  · rename_i h
    simp [Quota.mass,Nat.choose_eq_zero_of_lt (show n < j by omega)]

/-- The success probability with at most m errors, for any allowance m. -/
theorem copies_cdf (ha : source V A) (hf : test V F) (n m : ℕ) :
    expected A (copies (n := n) F) (fun k => if k ≤ m then 1 else 0) =
      ∑ j ∈ range (m+1), Quota.mass n (1 - score A F) j := by
  rw [copies_law ha hf]
  simp only [ite_mul,one_mul,zero_mul]
  rw [←sum_filter]
  apply sum_subset
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
  · intro j hj hs
    have h : n < j := by
      simp only [mem_range,mem_filter] at hj hs
      omega
    simp [Quota.mass,Nat.choose_eq_zero_of_lt h]

theorem copies_ge_mass (ha : source V A) (hf : test V F) {n j m : ℕ} (hj : j ≤ m) :
    Quota.mass n (1 - score A F) j ≤
      expected A (copies (n := n) F) (fun k => if k ≤ m then 1 else 0) := by
  have hs : 0 ≤ score A F := sum_nonneg fun i _ => rp_nonneg (ha.1 i) (hf.1 i)
  have he : 1 - score A F ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (score_le ha hf),sub_le_self _ hs⟩
  rw [copies_cdf ha hf]
  exact single_le_sum (f := Quota.mass n (1 - score A F))
    (fun i _ => Quota.mass_nonneg he n i) (mem_range.mpr (Nat.lt_succ_of_le hj))

#print axioms copies_law
#print axioms copies_mass
#print axioms copies_cdf
#print axioms copies_ge_mass

end QuantumLearning.ProcessReading
