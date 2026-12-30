import ParityGateAccuracy

/-!
# The binary prior and all proper marginals of the two list distributions
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ}

def givenParity (j : Bool) (a : Assignment n) : ℝ :=
  if truth a = bitSign j then 2/8^n else 0

lemma given_density (j : Bool) (a : Assignment n) :
    givenParity j a = (1+ bitSign j * truth a) / 8^n := by
  have h := hit (abs_truth a) (abs_bit j) 1
  simp only [mul_one] at h
  rw [← h,givenParity]
  split <;> simp

theorem uniform_mixture (a : Assignment n) :
    (givenParity false a + givenParity true a) / 2 = 1/8^n := by
  rw [given_density,given_density]
  norm_num [bitSign]
  ring

lemma signs_cancel : ∑ k, sign k = 0 := by
  norm_num [Label,Fin.sum_univ_succ,sign,negBit]

theorem conditioning (j : Bool) (f : Fin n → Label → ℝ) :
    (∑ a : Assignment n, givenParity j a * ∏ i, f i (a i)) =
    ((∏ i, ∑ k, f i k) + bitSign j * ∏ i, ∑ k, sign k * f i k) / 8^n := by
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => Label) f,
    Fintype.prod_sum (κ:=fun _ : Fin n => Label) (fun i k => sign k * f i k),
    Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [given_density,Finset.prod_mul_distrib,truth]
  ring

theorem proper_marginal (j : Bool) (f : Fin n → Label → ℝ) (i : Fin n)
    (hi : ∀ k, f i k = 1) :
    (∑ a : Assignment n, givenParity j a * ∏ u, f u (a u)) =
      (∏ u, ∑ k, f u k) / 8^n := by
  rw [conditioning]
  have h : (∏ u, ∑ k, sign k * f u k) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [hi,mul_one,signs_cancel]
  rw [h,mul_zero,add_zero]

theorem given_law (hn : 0 < n) (j : Bool) :
    (∑ a : Assignment n, givenParity j a) = 1 ∧ ∀ a : Assignment n, 0 ≤ givenParity j a := by
  constructor
  · have h := proper_marginal j (fun _ _ => 1) (⟨0,hn⟩:Fin n) (fun _ => rfl)
    have hp : (8:ℝ)^n ≠ 0 := by positivity
    simpa [Label,div_self hp] using h
  intro a
  rw [givenParity]
  split <;> positivity
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.given_density
#print axioms QuantumLearning.SwitchParity.uniform_mixture
#print axioms QuantumLearning.SwitchParity.signs_cancel
#print axioms QuantumLearning.SwitchParity.conditioning
#print axioms QuantumLearning.SwitchParity.proper_marginal
#print axioms QuantumLearning.SwitchParity.given_law
