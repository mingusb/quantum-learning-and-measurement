import ResetBridgeRecordReference
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open scoped ENNReal
open QuantumLearning.Control
variable {s : Set Y} {ν : Measure Y}

namespace PositiveLaw

variable (M : PositiveLaw Y α)

def density := M.density_exists.choose

theorem integrable : Integrable M.density M.reference := M.density_exists.choose_spec.1

theorem strong : StronglyMeasurable M.density := M.density_exists.choose_spec.2.1

theorem psd (y : Y) : (M.density y).PosSemidef := M.density_exists.choose_spec.2.2.1 y

theorem recover (hs : MeasurableSet s) :
    (∫ y in s, M.density y ∂M.reference) = M.op s :=
  M.density_exists.choose_spec.2.2.2 _ hs

theorem total : (∫ y, M.density y ∂M.reference) = M.op Set.univ := by
  simpa only [setIntegral_univ] using M.recover MeasurableSet.univ

theorem read (X : Mat α) (hs : MeasurableSet s) :
    (∫ y in s, rp (M.density y) X ∂M.reference) = rp (M.op s) X := by
  let L := (pairMap X).toContinuousLinearMap
  have hh := L.integral_comp_comm (M.integrable.integrableOn (s := s))
  rw [M.recover hs] at hh
  simp only [rp_comm _ X]
  exact hh

theorem trace_ae : ∀ᵐ y ∂M.reference, (M.density y).trace.re = M.size := by
  let L := (pairMap (1:Mat α)).toContinuousLinearMap
  have he (X) : L X = X.trace.re := (rp_comm _ _).trans (rp_one _)
  have hi := L.integrable_comp M.integrable
  simp only [he] at hi
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ (fun _ => M.size) hi (integrable_const _) ?_
  intro t ht _
  simp_rw [← rp_one]
  rw [M.read _ ht,rp_one,setIntegral_const,smul_eq_mul,M.reference_real ht,
    div_mul_cancel₀ _ (show M.size ≠ 0 from M.nonzero.ne')]

end PositiveLaw

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.PositiveLaw.recover
#print axioms QuantumLearning.Reset.Reuse.Records.PositiveLaw.read
#print axioms QuantumLearning.Reset.Reuse.Records.PositiveLaw.trace_ae
