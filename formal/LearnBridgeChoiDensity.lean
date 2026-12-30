import LearnBridgeStrongRadon

/-!
# Trace-normalized positive Choi densities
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

theorem existence :
    ∃ D : Y → Op (Register ι H), Integrable D P.reference ∧ StronglyMeasurable D ∧
      (∀ y, 0 ≤ D y) ∧ ∀ s, MeasurableSet s → (∫ y in s, D y ∂P.reference) = P.op s :=
  measurable_positive P.op P.absolutely P.positive

def density := P.existence.choose

theorem integrable : Integrable P.density P.reference := P.existence.choose_spec.1

theorem strong : StronglyMeasurable P.density := P.existence.choose_spec.2.1

theorem density_pos (y : Y) : 0 ≤ P.density y := P.existence.choose_spec.2.2.1 y

theorem density_integral (hs : MeasurableSet s) :
    (∫ y in s, P.density y ∂P.reference) = P.op s := P.existence.choose_spec.2.2.2 _ hs

theorem density_total :
    (∫ y, P.density y ∂P.reference) = P.op Set.univ := by
  simpa only [setIntegral_univ] using P.density_integral MeasurableSet.univ

theorem density_trace :
    ∀ᵐ y ∂P.reference, count (H := H) ι (P.density y) = (Module.finrank ℂ H : ℝ) := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ (fun _ => (Module.finrank ℂ H : ℝ))
    ((count (H := H) ι).integrable_comp P.integrable) (integrable_const _) ?_
  intro t ht _
  rw [(count (H := H) ι).integral_comp_comm P.integrable.integrableOn,
    P.density_integral ht,setIntegral_const,smul_eq_mul,P.reference_real ht]

#print axioms existence
#print axioms density_integral
#print axioms density_trace

end Process
end Choi
end Feedback
end QuantumLearning.Control
