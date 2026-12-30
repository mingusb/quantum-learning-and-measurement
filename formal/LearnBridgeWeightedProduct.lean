import LearnBridgeProgram
import LearnBridgeOrderedProduct

/-!
# Identifying the leading coefficient as a complex rectangle integral
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}
variable {p q : ℕ} {J : Letters n} {s : Fin n → Bool}
  {g : Fin n → ℝ → ℝ}

def factors (M : Bath E a) (J : Letters n) (g : Fin n → ℝ → ℝ) :=
  fun i => weighted M (J i) (g i)

omit [CompleteSpace E] in
theorem factors_integrable (M : Bath E a) (J : Letters n) (hg : Legal g)
    (T : ℝ) (r : Cells n m) (i : Fin n) :
    IntegrableOn (factors M J g i) (cell T (r i)) :=
  Generator.local_integrable (weighted_generator M (J i) (show Envelope (g i) from hg i)) _ _

omit [CompleteSpace E] in
theorem product_on_box (M : Bath E a) (J : Letters n) (hg : Legal g)
    (T : ℝ) (r : Cells n m) : IntegrableOn (product (factors M J g)) (box T r) := by
  rw [IntegrableOn, box, volume_pi, Measure.restrict_pi_pi]
  exact product_integrable (factors_integrable M J hg T r)

theorem lead_integral (M : Bath E a) (J : Letters n) {r : Cells n m} (hs : Compatible s r)
    (hT : 0 < T) (hg : Legal g) :
    lead (program M J s hT r hg) = ∫ x in box T r, product (factors M J g) x := by
  rw [program_lead M J hs, box, volume_pi, Measure.restrict_pi_pi]
  exact (product_integral (factors_integrable M J hg T r)).symm

omit [CompleteSpace E] in
theorem weighted_action (M : Bath E a) (J : Letters n) (g : Fin n → ℝ → ℝ)
    (x : Times n) (w : E) :
    product (factors M J g) x w = (test g x : ℂ) • act (M.couplings J) w x := by
  induction n with
  | zero => simp [product, test, act]
  | succ n ih =>
    rw [product_succ, act, test, Fin.prod_univ_succ, Complex.ofReal_mul]
    change (g 0 (x 0) : ℂ) • M.field (J 0) (x 0)
      (product (factors M (Fin.tail J) (Fin.tail g)) (Fin.tail x) w) = _
    rw [ih (Fin.tail J) (Fin.tail g) (Fin.tail x), map_smul, smul_smul]
    rfl

omit [CompleteSpace E] in
theorem weighted_expect (M : Bath E a) (J : Letters n) (g : Fin n → ℝ → ℝ) (x : Times n) :
    expect M.e (product (factors M J g) x) =
      amp (M.couplings J) M.e M.e x * test g x := by
  rw [expect_apply, weighted_action, inner_smul_right, mul_comm]
  rfl

#print axioms lead_integral
#print axioms weighted_expect

end QuantumLearning.Control.Probe
