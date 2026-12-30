import ReceiverDecisionInstrument
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Retaining the visible and unobserved Kraus labels coherently
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open scoped InnerProductSpace

variable {Y J H F : Type*} [Fintype Y] [Fintype J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev Register (Y F : Type*) [Fintype Y] [NormedAddCommGroup F] :=
  PiLp 2 (fun _ : Y => F)

def stack (M : Y → H →ₗ[ℂ] F) : H →ₗ[ℂ] Register Y F where
  toFun u := WithLp.toLp 2 (fun y => M y u)
  map_add' v u := by
    apply PiLp.ext
    intro y
    exact map_add (M y) v u
  map_smul' c u := by
    apply PiLp.ext
    intro y
    exact map_smul (M y) c u

lemma stack_norm (M : Y → H →ₗ[ℂ] F) (u : H) :
    ‖stack M u‖^2 = ∑ y, ‖M y u‖^2 := PiLp.norm_sq_eq_of_L2 _ _

def retain (M : Instrument H F Y) : H →ₗᵢ[ℂ] Register Y F where
  toLinearMap := stack M.op
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (stack_norm M.op v).trans (M.total v)

variable [CompleteSpace H] [CompleteSpace F]
variable (K : Y → J → H →L[ℂ] F)

def complete : Prop :=
  ∀ v, ∑ y, ∑ j, (K y j).adjoint (K y j v) = v

lemma kraus_total (hk : complete K) (u : H) :
    (∑ y, ∑ j, ‖K y j u‖^2) = ‖u‖^2 := by
  have he := congrArg (fun v => ⟪u,v⟫_ℂ) (hk u)
  simp only [inner_sum,ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K] at he
  exact_mod_cast he

def kraus (hk : complete K) : Instrument H (Register J F) Y where
  op y := stack (fun j => (K y j).toLinearMap)
  total u := by
    simp only [stack_norm]
    exact kraus_total K hk u

theorem coherent_record (hk : complete K) :
    ∃ U : H →ₗᵢ[ℂ] Register Y (Register J F), ∀ u,
      (∀ y j, U u y j = K y j u) ∧ (∀ y, ‖U u y‖^2 = ∑ j, ‖K y j u‖^2) := by
  refine ⟨retain (kraus K hk), fun u => ⟨fun _ _ => rfl,fun y => ?_⟩⟩
  exact stack_norm (fun j => (K y j).toLinearMap) u

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.stack_norm
#print axioms QuantumLearning.Receiver.Decision.Confined.kraus_total
#print axioms QuantumLearning.Receiver.Decision.Confined.coherent_record

