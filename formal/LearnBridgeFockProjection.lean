import LearnBridgeFockBound

/-!
# Projection to at most q particles
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}

def cut (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (q : ℕ) : Op (Space E) :=
  ∑ i ∈ range (q+1), (put i).comp (put i).adjoint

theorem cut_apply (q : ℕ) (v : Space E) : cut E q v = ∑ i ∈ range (q+1), put i (v i) := by
  simp only [cut,sum_apply,ContinuousLinearMap.comp_apply,adjoint_put]

theorem cut_put (q : ℕ) (v : Grade E n) :
    cut E q (put n v) = if n ≤ q then put n v else 0 := by
  rw [cut_apply]
  by_cases hn : n ≤ q
  · rw [ite_eq_left hn,sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le hn)),get_put]
    intro i _ hi
    rw [get_other v hi,map_zero]
  rw [ite_eq_right hn]
  refine sum_eq_zero fun i hi => ?_
  have ht := mem_range.mp hi
  rw [get_other v (show i ≠ n by omega),map_zero]

theorem cut_idem (q : ℕ) : cut E q * cut E q = cut E q := by
  apply ext_put
  intro n v
  change cut E q (cut E q (put n v)) = _
  by_cases h : n ≤ q <;> simp [cut_put,h]

theorem cut_self (q : ℕ) : IsSelfAdjoint (cut E q) := by
  change (cut E q).adjoint = _
  simp only [cut,map_sum,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]

theorem cut_norm (q : ℕ) : ‖cut E q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [cut_apply,one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he : ‖∑ i ∈ range (q+1), put i (v i)‖^2 = ∑ i ∈ range (q+1), ‖v i‖^2 := by
    simpa [put] using lp.norm_sum_single (p := 2) (by simp) v (range (q+1))
  rw [he]
  simpa using lp.sum_rpow_le_norm_rpow (by simp) v (range (q+1))

theorem cut_tends (v : Space E) : Tendsto (fun q => cut E q v) atTop (𝓝 v) := by
  simp_rw [cut_apply]
  exact (put_series v).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem cut_vacuum (q : ℕ) : cut E q (vacuum E) = vacuum E := by
  rw [vacuum,cut_put,ite_eq_left (Nat.zero_le _)]

#print axioms cut_idem
#print axioms cut_tends

end Boson
end QuantumLearning.Stationary
