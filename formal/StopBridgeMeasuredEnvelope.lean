import StopBridgeMeasuredBranch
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
variable [DecidableEq α] [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation α (A i)} {good : ι → Prop} {G : ι → Ω → E → ℝ}
structure Distribution (X : E → Mat α) (P : Ω → E → ℝ) : Prop where
  pos : ∀ y x, 0 ≤ P y x
  total : ∀ x, ∑ y, P y x = (X x).trace.re

omit [DecidableEq α] in
theorem Distribution.dom (h : Distribution X P) (y : Ω) (x : E) :
    ‖P y x‖ ≤ (X x).trace.re := by
  rw [Real.norm_of_nonneg (h.pos y x),← h.total]
  exact single_le_sum (f:=fun z => P z x) (fun z _ => h.pos z x) (mem_univ y)

omit [IsFiniteMeasure μ] in
theorem Normalized.envelope (hn : Normalized μ C)
    (hg : ∀ᵐ i ∂μ, good i) (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) μ)
    (h : ∀ i, good i → Distribution ((C i).push ∘ X) (G i)) (y : Ω) (x : E) :
    Integrable (fun i => G i y x) μ := by
  refine ((pairMap (X x)).toContinuousLinearMap.integrable_comp hn.integrable).mono'
    (hm y x) ?_
  filter_upwards [hg] with i hi
  change ‖G i y x‖ ≤ rp (X x) ((C i).pull 1)
  rw [rp_comm,rp,← (C i).trace_push]
  exact (h i hi).dom y x

theorem select {R : Family Ω E} (hc : Closed R) (hr : Scalable R)
    (hn : Normalized μ C) (hg : ∀ᵐ i ∂μ, good i)
    (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) μ)
    (hw : W.FG) (hs : ∀ i, good i → ∀ y, G i y ∈ W)
    (h : ∀ i, good i → Distribution ((C i).push ∘ X) (G i))
    (hr' : ∀ i, good i → R ((C i).push ∘ X) (G i)) :
    R X (Aggregate μ G) :=
  compactify hc hr hn hg (hn.envelope hg hm h) hw hs hr'

#print axioms Normalized.envelope
#print axioms select
end MeasurablePolicy
end QuantumLearning.StopBridge
