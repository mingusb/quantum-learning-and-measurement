import CombFactorExposure
import CombFactorFrequency

/-!
# Finite sech schedules satisfy the general physical turn conditions
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {A B E : Type} [Fintype A] [Fintype B]

namespace LiveGate
open Pulse Submodule InnerProductSpace
variable [DecidableEq A] [DecidableEq B] (u : LiveGate A B)

def enter : Ket A →ₗᵢ[ℂ] Ket (B × Bool) := (cleanEmbedding B).comp u.program.free

def active (z : ℂ) : Matrix (B × Bool) A ℂ :=
  columns (fun i => u.basisPath i (Dynamics.project z) u.duration)

def update (κ : ℝ) : Update A (B × Bool) :=
  ⟨u.active, u.full κ 1, u.energy⟩

theorem update_edge (κ x : ℝ) : (u.update κ).active (edge x) = u.transfer x := by
  change u.active (edge x) = _
  rw [active, Dynamics.project_eq (edge_re x).ge]
  rfl

theorem pathData (v : Ket A) : PathData u.experiment (u.enter v) (u.path v) :=
  ⟨fun z _ => u.path_start v z,
    fun z _ => (u.path_ode v z).ac (duration_nonneg u.nonnegative _),
    fun z _ => (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (u.path_ode v z).ode⟩

omit [DecidableEq A] in
theorem referenceData (v : Ket A) :
    ReferenceData u.experiment (u.enter v) (fun _ => u.input v) (u.omitted v) := by
  refine ⟨rfl, fun _ _ => rfl, ?_,
    (schedule_energy (cleanEmbedding B) (basisKet (u.auxiliary,true)) (basisKet_norm _)
      (leakage_orthogonal _) u.nonnegative u.program.pulses (u.program.free v)).1, ?_⟩
  · exact (LipschitzOnWith.of_dist_le_mul (K := 0) (by intros; simp)).absolutelyContinuousOnInterval
  · refine Eventually.of_forall fun t => ?_
    let w := basisKet (u.auxiliary,true)
    have hz : rankOne ℂ w w (u.input v) = 0 := by rw [rankOne_apply, input, leakage_orthogonal, zero_smul]
    refine ⟨hz, hz, 0, hasDerivAt_const t _, fun y => ?_⟩
    change ⟪y, u.omitted v t - 0⟫_ℂ = ⟪rankOne ℂ w w y, u.omitted v t⟫_ℂ
    have he (a b : Ket (B × Bool)) : ⟪rankOne ℂ w w a,b⟫_ℂ = ⟪a,rankOne ℂ w w b⟫_ℂ := by
      rw [rankOne_apply, rankOne_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
    rw [he, sub_zero]
    exact congrArg (fun r => ⟪y,r⟫_ℂ)
      (schedule_reference _ _ (basisKet_norm _) (leakage_orthogonal _) _ _ _ _).symm

theorem exposed (κ : ℝ) :
    Exposed (u.update κ) u.experiment u.enter ⟨LinearMap.id, fun _ => rfl⟩ := by
  intro v
  refine ⟨u.path v, fun _ => u.input v, u.omitted v, u.pathData v, u.referenceData v, ?_,
    u.full_reference κ v, rfl⟩
  intro z
  change act (u.active z) v = _
  rw [active, act_columns]
  rfl

theorem valid (κ : ℝ) : (u.update κ).Valid := (u.exposed κ).valid

omit [DecidableEq A] in
theorem energy_zero : u.energy 0 = 0 := by
  rw [energy_eq, map_zero]
  have h (l : Pulse.SimpleTrain (Ket B)) : finiteEnergy u.cutoff l 0 = 0 := by
    induction l with
    | nil => rfl
    | cons y l ih => simp [finiteEnergy, ih]
  exact h _

end LiveGate
end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.LiveGate.exposed
#print axioms QuantumLearning.CombFactor.LiveGate.valid

