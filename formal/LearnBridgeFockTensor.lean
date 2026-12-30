import LearnBridgeFockEquation
import LearnBridgeSendOperator

/-!
# Amplifying a field through the control tensor factor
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
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)

omit [CompleteSpace H] in
theorem tensor_mul (A C : Op E) (B D : Op H) :
    action A B * action C D = action (A*C) (B*D) := by
  apply Joint.ext
  intro x u
  change action A B (action C D (atom x u)) = _
  rw [action_atom,action_atom,action_atom]
  rfl

theorem tensor_adjoint (A : Op F) (B : Op H) :
    star (action A B) = action (star A) (star B) := by
  apply Joint.ext
  intro x u
  apply atom_eq
  intro y v
  change inner ℂ (atom y v) ((action A B).adjoint (atom x u)) =
    inner ℂ (atom y v) (action A.adjoint B.adjoint (atom x u))
  rw [ContinuousLinearMap.adjoint_inner_right,action_atom,action_atom,
    atom_inner,atom_inner,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]

def amplify : Op E →L[ℂ] Op (Joint E H) :=
  LinearMap.mkContinuous
    { toFun := fun A => action A 1
      map_add' := by
        intro A B
        apply Joint.ext
        intro x u
        simp only [add_apply,action_atom,add_atom]
      map_smul' := by
        intro c A
        apply Joint.ext
        intro x u
        simp only [RingHom.id_apply,smul_apply,action_atom,smul_atom] } 1
    (by
      intro A
      rw [one_mul]
      exact (action_bound A (1 : Op H)).trans
        (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le))

omit [CompleteSpace H] in
theorem amplify_norm (A : Op E) : ‖amplify (H := H) A‖ ≤ ‖A‖ :=
  (action_bound A (1 : Op H)).trans
    (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

omit [CompleteSpace H] in
theorem tensor_factors (A : Op E) (B : Op H) :
    action A B = amplify A * sendL B := by
  change action A B = action A 1 * action 1 B
  rw [tensor_mul,one_mul,mul_one]

omit [CompleteSpace H] in
theorem tensor_measurable {A : ℝ → Op E} {B : ℝ → Op H}
    (hA : StronglyMeasurable A) (hB : StronglyMeasurable B) :
    StronglyMeasurable (fun t => action (A t) (B t)) := by
  simp_rw [tensor_factors]
  exact (amplify.continuous.comp_stronglyMeasurable hA).mul
    (sendL.continuous.comp_stronglyMeasurable hB)

#print axioms tensor_mul
#print axioms tensor_adjoint
#print axioms tensor_measurable

end Boson
end QuantumLearning.Stationary
