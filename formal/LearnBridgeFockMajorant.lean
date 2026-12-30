import LearnBridgeFockCommutation

/-!
# The factorial majorant, also summable after applying one further field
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
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}

def levelSize (q n : ℕ) : ℝ := √((q+1).ascFactorial n:ℝ)

def size (a : ℝ) (q n : ℕ) := levelSize q n * bound a n

def weighted (a : ℝ) (q n : ℕ) := √((q:ℝ)+n+1) * size a q n

theorem level_succ (q n : ℕ) :
    levelSize q (n+1) = √((q:ℝ)+n+1) * levelSize q n := by
  simp only [levelSize,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Real.sqrt_mul (by positivity : 0 ≤ (q:ℝ)+1+n)]
  rw [add_right_comm]

theorem level_formula (q n : ℕ) :
    levelSize q n = √(((q+n).factorial:ℝ) / q.factorial) := by
  rw [← Nat.factorial_mul_ascFactorial,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem size_nonneg (ha : 0 ≤ a) (q n : ℕ) : 0 ≤ size a q n := by
  unfold size levelSize bound
  positivity

theorem size_succ (a : ℝ) (q n : ℕ) :
    size a q (n+1) = (a / (n+1:ℝ)) * weighted a q n := by
  unfold weighted size bound
  rw [level_succ,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem eventual_sqrt (a : ℝ) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, √((q:ℝ)+n+1+1) * a ≤ (n+1:ℝ)/2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (8*a^2)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (q+1)] with n h hq
  have hn : 8*a^2 ≤ n := hm.le.trans (by exact_mod_cast h)
  have hl : (q:ℝ)+1 ≤ n := by exact_mod_cast hq
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg a),
    mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ n+1)]

theorem weighted_summable (ha : 0 ≤ a) (q : ℕ) : Summable (weighted a q) := by
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  filter_upwards [eventual_sqrt a q] with n hn
  have h₀ : 0 ≤ weighted a q n := mul_nonneg (Real.sqrt_nonneg _) (size_nonneg ha _ _)
  have h₁ : 0 ≤ weighted a q (n+1) := mul_nonneg (Real.sqrt_nonneg _) (size_nonneg ha _ _)
  rw [Real.norm_of_nonneg h₀,Real.norm_of_nonneg h₁,weighted,size_succ,
    Nat.cast_add,Nat.cast_one,← add_assoc,← mul_assoc,← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) h₀
  linarith

theorem size_summable (ha : 0 ≤ a) (q : ℕ) : Summable (size a q) :=
  .of_nonneg_of_le (size_nonneg ha _) (fun n =>
    le_mul_of_one_le_left (size_nonneg ha _ _)
      (Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity)))) (weighted_summable ha q)

#print axioms level_formula
#print axioms weighted_summable
#print axioms size_summable

end Boson
end QuantumLearning.Stationary
