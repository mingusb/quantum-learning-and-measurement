import LearnBridgeCqState

/-!
# Integrating measurable unnormalized continuation states
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

namespace State
variable {K : Y → State Ω I}

structure Bundle (ν : Measure Y) (K : Y → State Ω I) : Prop where
  strong : ∀ s, MeasurableSet s → StronglyMeasurable fun y => (K y).op s
  mass : Integrable (fun y => (K y).total) ν

namespace Bundle
variable (h : Bundle ν K)

theorem integrable (h : Bundle ν K) (hs : MeasurableSet s) :
    Integrable (fun y => (K y).op s) ν :=
  h.mass.mono' (h.strong s hs).aestronglyMeasurable
    (Eventually.of_forall fun y => ((K y).bound hs).trans ((K y).weight_bound hs))

theorem summation (h : Bundle ν K) {f : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (f n))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun i => ∫ y, (K y).op (f i) ∂ν) (∫ y, (K y).op (⋃ i, f i) ∂ν) := by
  refine hasSum_integral_of_dominated_convergence
    (fun i y => (K y).weight (f i)) (fun i => (h.integrable (hm i)).1)
    (fun i => Eventually.of_forall fun y => (K y).bound (hm i))
    (Eventually.of_forall fun y => ((K y).add hm hd).summable) ?_
    (Eventually.of_forall fun y => (K y).op.m_iUnion hm hd)
  simp_rw [fun y => ((K y).add hm hd).tsum_eq,weight_pair]
  exact (pairL 1).integrable_comp (h.integrable (MeasurableSet.iUnion hm))

def mix (h : Bundle ν K) : State Ω I where
  op :=
    { measureOf' := fun s => ∫ y, (K y).op s ∂ν
      empty' := by simp_rw [fun y => (K y).op.empty]; exact integral_zero _ _
      not_measurable' := by
        intro s hs
        simp_rw [show ∀ y, (K y).op s = 0 from fun y => (K y).op.not_measurable' hs]
        exact integral_zero _ _
      m_iUnion' := fun _ hm hd => h.summation hm hd }
  positive s hs := integral_nonneg fun y => (K y).positive s hs

theorem mix_apply (s : Set Ω) : h.mix.op s = ∫ y, (K y).op s ∂ν := rfl

theorem mix_weight (hs : MeasurableSet s) :
    h.mix.weight s = ∫ y, (K y).weight s ∂ν := by
  simp_rw [weight_pair,h.mix_apply]
  exact ((pairL 1).integral_comp_comm (h.integrable hs)).symm

theorem mix_total : h.mix.total = ∫ y, (K y).total ∂ν := h.mix_weight MeasurableSet.univ

#print axioms summation
#print axioms mix_total

end Bundle
end State
end Cq
end QuantumLearning.Control
