import LearnBridgeSeqMatrices
import LearnBridgeSeqAdditive

/-!
# Countably additive positive output state in the limit of a Cauchy transcript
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

open Variation (cut cut_measurable)
variable {f : ℕ → Set Ω} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f))

include hf hd in
theorem cuts (P : State Ω I) (L : Finset ℕ) : P.op (cut f L) = ∑ i ∈ L, P.op (f i) :=
  VectorMeasure.of_biUnion_finset (fun _ _ _ _ hij => hd hij) (fun i _ => hf i)

include h ht hf hd in
theorem additive : HasSum (fun i => matrix z Q (f i)) (matrix z Q (⋃ i, f i)) := by
  have he (L : Finset ℕ) : matrix z Q (cut f L) = ∑ i ∈ L, matrix z Q (f i) := by
    refine tendsto_nhds_unique (h.tends ht (cut_measurable hf L)) ?_
    refine (tendsto_finsetSum (f := fun i n => (Q (z n)).op (f i)) L
      (fun i _ => h.tends ht (hf i))).congr (fun n => (cuts hf hd _ _).symm)
  apply tendsto_congr he |>.mp
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := h.uniform ht (ε/3) (by positivity)
  let U := (Q (z N)).op
  have hh : Tendsto (fun L => U (cut f L)) atTop (𝓝 (U (⋃ i, f i))) :=
    (U.m_iUnion hf hd).congr fun L => (cuts hf hd _ _).symm
  filter_upwards [Metric.tendsto_nhds.mp hh (ε/3) (by positivity)] with L hL
  refine (dist_triangle4 _ (U (cut f L)) (U (⋃ i, f i)) _).trans_lt ?_
  rw [dist_comm _ (U (cut f L))]
  have ha : dist (U (cut f L)) (matrix z Q (cut f L)) < ε/3 := hN N le_rfl _ (cut_measurable hf L)
  have hb : dist (U (⋃ i, f i)) (matrix z Q (⋃ i, f i)) < ε/3 := hN N le_rfl _ (MeasurableSet.iUnion hf)
  linarith

def limit (h : Half z Q) (ht : ∀ x, (Q x).total = 1) : State Ω I where
  op :=
    { measureOf' := matrix z Q
      empty' := tendsto_nhds_unique (h.tends ht MeasurableSet.empty)
        (by simp only [VectorMeasure.empty]; exact tendsto_const_nhds)
      not_measurable' := by
        intro s hs
        exact Tendsto.limUnder_eq (f := atTop)
          (show Tendsto (fun n => (Q (z n)).op s) atTop (𝓝 0) from
            tendsto_const_nhds.congr (fun n => ((Q (z n)).op.not_measurable' hs).symm))
      m_iUnion' := fun _ hm hd => h.additive ht hm hd }
  positive _ hs := ge_of_tendsto (h.tends ht hs)
    (Eventually.of_forall fun n => (Q (z n)).positive _ hs)

#print axioms additive
#print axioms limit

end Half

end Subsequence
end QuantumLearning.Control.Cq
