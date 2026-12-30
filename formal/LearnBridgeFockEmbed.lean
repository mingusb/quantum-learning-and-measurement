import LearnBridgeFockRead

/-!
# An isometric dilation of a single, possibly unbounded-weight, operation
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

open Wick During
open Wick.Readout (Budget)
open QuantumLearning.Control.Readout (Detector effect state)
open QuantumLearning.Control.Feedback (Instrument action_slide send_comp exitAt enter Stack small_comp)
variable {ι : Type} [Fintype ι] {M G s d : ℝ}
    (A : Budget ι G) (P : Spectrum ι M) (S : Program ι H)
namespace Dilation
variable (W : H →L[ℂ] F)

def Cell (H F : Type) : Bool → Type
  | false => H
  | true => F

instance cellNormed (i : Bool) : NormedAddCommGroup (Cell H F i) := by
  cases i <;> simp only [Cell] <;> infer_instance

instance cellInner (i : Bool) : InnerProductSpace ℂ (Cell H F i) := by
  cases i
  · exact (inferInstance : InnerProductSpace ℂ H)
  exact (inferInstance : InnerProductSpace ℂ F)

instance cellComplete (i : Bool) : CompleteSpace (Cell H F i) := by
  cases i
  · exact (inferInstance : CompleteSpace H)
  exact (inferInstance : CompleteSpace F)

instance cellFinite [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] (i : Bool) :
    FiniteDimensional ℂ (Cell H F i) := by
  cases i
  · exact (inferInstance : FiniteDimensional ℂ H)
  exact (inferInstance : FiniteDimensional ℂ F)

abbrev Register (H F : Type) := Stack (Cell H F)

def columns : (i : Bool) → H →L[ℂ] Cell H F i
  | false => rejected W
  | true => shrink W

def store : H →ₗᵢ[ℂ] Register H F where
  toLinearMap := (enter (columns W)).toLinearMap
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖enter (columns W) v‖^2 = _
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_bool]
    exact complementary_norm W v

def extract : Register H F →L[ℂ] F :=
  (divisor W : ℂ) • (exitAt (R := Cell H F) true : Register H F →L[ℂ] F)

theorem recover (v : H) :
    extract W ((store W).toContinuousLinearMap v) = W v := shrink_cancel W v

theorem recover_joint (v : Joint E H) :
    send (extract W) (send (store W).toContinuousLinearMap v) = send W v := by
  rw [send_comp,show (extract W).comp (store W).toContinuousLinearMap = W from
    ContinuousLinearMap.ext (recover W)]

#print axioms recover
#print axioms recover_joint

end Dilation
end Boson
end QuantumLearning.Stationary
