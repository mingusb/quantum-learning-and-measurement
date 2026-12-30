import LearnBridgeSeqMatrixLimit

/-!
# Completeness in the integrated trace metric for normalized output states
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Cq
namespace Subsequence
open Calibration.Subsequence
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {X : Type*} {z : ℕ → X} {Q : X → State Ω I} {ν : Measure Y}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
namespace Half
variable {s : Set Ω} (h : Half z Q) (ht : ∀ x, (Q x).total = 1)

theorem total : (h.limit ht).total = 1 := by
  rw [State.total,State.weight_pair]
  refine tendsto_nhds_unique
    ((pairL 1).continuous.continuousAt.tendsto.comp (h.tends ht MeasurableSet.univ)) ?_
  exact tendsto_const_nhds.congr fun n => ((ht (z n)).symm.trans (State.weight_pair _ _))

theorem scores (D : Test Ω I J) :
    Tendsto (fun n => D.value (Q (z n))) atTop (𝓝 (D.value (h.limit ht))) := by
  unfold Test.value
  exact tendsto_finsetSum _ fun j _ =>
    (pairL (D.ask j)).continuous.continuousAt.tendsto.comp
      (h.tends ht (D.split.cell_measurable j))

theorem convergence :
    Tendsto (fun n => half (Q (z n)) (h.limit ht)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n hn
  have heq := (ht (z n)).trans (h.total ht).symm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Cq.nonneg _ _ heq)]
  refine lt_of_le_of_lt (half_le _ _ heq (half_pos he).le ?_) (half_lt_self he)
  intro J fJ D
  refine le_of_tendsto ((tendsto_const_nhds (x := D.value (Q (z n)))).sub
    (h.scores ht D)).abs ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (D.le_half _ _ ((ht _).trans (ht _).symm)).trans (hN n hn m hm).le

#print axioms total
#print axioms convergence

end Half

end Subsequence
end QuantumLearning.Control.Cq
