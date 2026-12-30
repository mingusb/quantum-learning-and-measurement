import WordSelectionBisection

/-!
# Ratio approximation at unknown signal strength
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {A : Type*}

variable {α x y : ℝ} (P : Scheme A) {s : ℕ}

theorem Scheme.solve (hα : α ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y)
    (hs : 1 + P.cost (P.ask 0) ≤ factor s)
    (ho : ∀ q : ℝ, 0 ≤ q → α * (x - q*y) ≤ P.x (P.ask q) - q * P.cost (P.ask q)) :
    0 ≤ P.ratio (P.result s) ∧ 128 / 129 * (α * (x / (1+y))) ≤ P.ratio (P.result s) := by
  have start : 0 ≤ P.ratio (P.ask 0) := div_nonneg P.start (P.denom _).le
  have hpos : 0 < 1 + y := by positivity
  have budget : P.x (P.ask 0) ≤ factor s * P.ratio (P.ask 0) := by
    calc
      _ = (1 + P.cost (P.ask 0)) * P.ratio (P.ask 0) := by
        rw [Scheme.ratio, mul_div_cancel₀ _ (P.denom _).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hs start
  apply P.retain _ _ _ start
  · refine le_trans ?_ budget
    have hv := ho 0 le_rfl
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith [mul_nonneg P.start hy]
  · intro q hq hr
    rw [← mul_div_assoc, le_div_iff₀ hpos] at hr
    apply (P.test _ _).mpr
    refine le_trans ?_ (ho q hq)
    linarith [mul_le_mul_of_nonneg_right hα.2 (mul_nonneg hq hy)]

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.Scheme.solve

