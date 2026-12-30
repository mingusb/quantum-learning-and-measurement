import StopBridgeControlsChoi
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Schedules

theorem degree_zero : polynomial W 0 = 1 := by
  rw [polynomial,constants,Submodule.one_eq_span]

theorem degree_add (a b : ℕ) :
    polynomial W a * polynomial W b ≤ polynomial W (a+b) := by
  induction b with
  | zero => rw [degree_zero,mul_one,add_zero]
  | succ b ih =>
    rw [Nat.add_succ,polynomial,Submodule.mul_sup,
      mul_left_comm (polynomial W a) W]
    exact sup_le_sup ih (mul_le_mul_right ih _)

def responses (B : Multiset ℕ) (W : Submodule ℝ (ℝ → ℝ)) :=
  W * polynomial components B.sum

theorem rank (B : Multiset ℕ) (hw : W.FG) : (responses B W).FG :=
  hw.mul (polynomial_fg components_fg _)

theorem add (h : n ∈ B) :
    responses (B.erase n) (W * polynomial components n) ≤ responses B W := by
  have hs : n + (B.erase n).sum = B.sum :=
    (Multiset.sum_cons _ _).symm.trans (congrArg Multiset.sum (Multiset.cons_erase h))
  unfold responses
  rw [mul_assoc,← hs]
  exact mul_le_mul_right (degree_add _ _) _

#print axioms degree_add
#print axioms rank
#print axioms add
end Controls
end QuantumLearning.StopBridge.Circle
