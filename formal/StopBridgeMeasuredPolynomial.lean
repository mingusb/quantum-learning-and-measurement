import StopBridgeMeasuredBroad
import StopBridgeFlexible
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
namespace Settings
open WordFamily Exclusive Declared
variable {n m : ℕ}
def polynomial (W : Submodule ℝ (E → ℝ)) : ℕ → Submodule ℝ (E → ℝ)
  | 0 => constants E
  | n+1 => polynomial W n ⊔ W * polynomial W n

theorem polynomial_fg (h : W.FG) (n : ℕ) : (polynomial W n).FG := by
  induction n with
  | zero => exact constants_fg _
  | succ n ih => exact ih.sup (h.mul ih)

theorem polynomial_mono (W : Submodule ℝ (E → ℝ)) : Monotone (polynomial W) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

theorem product {z : ι → E → ℂ} (T : Finset ι)
    (hz : ∀ i ∈ T, Contains W (z i)) :
    Contains (polynomial W T.card) (fun x => ∏ j ∈ T, z j x) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro L
    simp only [prod_empty,card_empty,polynomial,constants]
    exact Submodule.mem_span_singleton.mpr ⟨L 1,funext fun _ => mul_one _⟩
  | @insert i T hi ih =>
    have h := (hz i (mem_insert_self _ _)).bilinear
      (ih fun j hj => hz j (mem_insert_of_mem hj)) (LinearMap.mul ℝ ℂ)
    intro L
    simp only [prod_insert hi,card_insert_of_notMem hi,polynomial]
    exact (le_sup_right : W * polynomial W T.card ≤ polynomial W T.card ⊔ _) (h L)

omit [Fintype α] [DecidableEq α] in
theorem entry (hx : Contains W X) (a b : α) : Contains W (fun x => X x a b) :=
  fun L => hx (L.comp (entryLinearMap ℝ ℂ a b))

theorem matrix (h : ∀ a b, Contains W (fun x => X x a b)) : Contains W X := by
  intro L
  have he : (fun x => L (X x)) = ∑ i, ∑ j, fun x => L (Matrix.single i j (X x i j)) := by
    funext x
    conv_lhs => rw [Matrix.matrix_eq_sum_single (X x)]
    simp only [map_sum,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    h i j (L.comp (Matrix.singleLinearMap ℝ i j))

#print axioms polynomial_fg
#print axioms product
#print axioms matrix
end Settings
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
