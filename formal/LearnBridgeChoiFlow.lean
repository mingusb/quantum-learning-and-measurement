import LearnBridgeChoiRecovery

/-!
# Choi flow on entangled inputs and arbitrary output observables
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe (Op)
open Setting Joint
open Readout Volterra
namespace Feedback

open Filter TopologicalSpace
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {s : Set Y}
  {ι : Type} [Fintype ι] [CompleteSpace H]

namespace Choi
variable [FiniteDimensional ℂ H] [Nontrivial H]

namespace Process
variable (P : Process Y ι H)

omit [Nontrivial H] [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem commute_remote (B : Op E) (L : H →L[ℂ] G) (v : Joint E H) :
    action B (1:Op G) (send L v) = send L (action B (1:Op H) v) :=
  (action_slide B 1 1 L (by intro x; rfl) v).symm

theorem off_diagonal (i j : ι) (hs : MeasurableSet s) (v w : Joint E H) :
    (∫ y in s, inner ℂ (send (P.component i y) v) (send (P.component j y) w) ∂P.reference) =
      inner ℂ v (send (block (H := H) i j (P.op s)) w) := by
  let L : Op H →L[ℂ] ℂ :=
    (innerSL ℂ v).comp ((ContinuousLinearMap.apply ℂ (Joint E H) w).comp sendL)
  have he (y) : inner ℂ (send (P.component i y) v) (send (P.component j y) w) =
      L (block (H := H) i j (P.density y)) := by
    rw [← ContinuousLinearMap.adjoint_inner_right,send_adjoint,send_comp,P.row_product]
    rfl
  simp_rw [he]
  rw [L.integral_comp_comm ((block (H := H) i j).integrable_comp P.integrable).integrableOn,
    (block (H := H) i j).integral_comp_comm P.integrable.integrableOn,P.density_integral hs]
  rfl

theorem entangled (i j : ι) (hs : MeasurableSet s)
    (B : Op E) (v w : Joint E H) :
    (∫ y in s, inner ℂ (send (P.component i y) v)
      (action B (1:Op (Register ι H)) (send (P.component j y) w)) ∂P.reference) =
        inner ℂ v (send (block (H := H) i j (P.op s)) (action B (1:Op H) w)) := by
  simp_rw [commute_remote]
  exact P.off_diagonal i j hs v _

#print axioms off_diagonal
#print axioms entangled

end Process
end Choi
end Feedback
end QuantumLearning.Control
