import ParityGateDistribution

/-!
# The exact upper bound on choosing the order with classical information
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ}

def gain (E : Panel n) :=
  (∑ a : Assignment n, ∑ t : Answer n, bitSign t.2 * (truth a * chance E a t))/8^n

def success (E : Panel n) :=
  (∑ a : Assignment n, ∑ t : Answer n,
    if truth a = bitSign t.2 then chance E a t else 0) /8^n

theorem gain_formula (E : Panel n) :
    gain E = ∑ t : Answer n, bitSign t.2 *
      rp (E t) (Stream.tensor (fun _ : Fin n => contrast)) := by
  rw [gain,Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum,mul_div_assoc,← ensemble_score (E t) t.1]
  rfl

lemma hit {x y : ℝ} (hx : |x|=1) (hy : |y|=1) (p : ℝ) :
    2*(if x=y then p else 0) = p+y*(x*p) := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with rfl|rfl <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hy with rfl|rfl <;> norm_num <;> ring

lemma scale (n : ℕ) : (∑ _a : Assignment n, (1:ℝ)) = 8^n := by
  simp [Assignment,Label]

theorem twice_success {E : Panel n} (h : interleaved E) :
    2*success E = 1 + gain E := by
  have hn : (8:ℝ)^n ≠ 0 := by positivity
  rw [success,gain,← mul_div_assoc,div_eq_iff hn,add_mul,one_mul,
    div_mul_cancel₀ _ hn,← scale n,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  simp only [hit (abs_truth _) (abs_bit _),Finset.sum_add_distrib,(input_law h _).2]

theorem gain_bound {E : Panel n} (h : interleaved E) :
    gain E ≤ b^n := by
  have g := adaptive_mass (Z:=fun _ _ => upper) (X:=fun _ _ => earlier)
    (fun _ _ => upper_trace) h
  have he : (∑ t : Answer n, rp (E t) (Stream.tensor (fun _ : Fin n => upper))) = b^n := by
    simpa only [rp,Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re]
      using! congrArg Complex.re g
  rw [gain_formula,← he]
  apply Finset.sum_le_sum
  intro t _
  apply (le_abs_self _).trans
  rw [abs_mul,abs_bit,one_mul]
  exact tensor_sandwich (branch_positive h _)

def ceiling (n : ℕ) := (1+b^n)/2

theorem success_bound {E : Panel n} (h : interleaved E) :
    success E ≤ ceiling n := by
  unfold ceiling
  linarith only [twice_success h,gain_bound h]

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.gain_formula
#print axioms QuantumLearning.SwitchParity.hit
#print axioms QuantumLearning.SwitchParity.scale
#print axioms QuantumLearning.SwitchParity.twice_success
#print axioms QuantumLearning.SwitchParity.gain_bound
#print axioms QuantumLearning.SwitchParity.success_bound
