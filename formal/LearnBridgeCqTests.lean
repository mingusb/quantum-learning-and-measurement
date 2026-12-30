import LearnBridgeCqMixture

/-!
# Adaptive measurement of a quantum register after a finite partition of its record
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
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

structure Split (Ω J : Type) [MeasurableSpace Ω] where
  label : Ω → J
  measurable : ∀ j, MeasurableSet {ω | label ω = j}

structure Test (Ω I J : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I] where
  split : Split Ω J
  ask : J → Mat I
  lo : ∀ j, 0 ≤ ask j
  hi : ∀ j, ask j ≤ 1

namespace Split
variable (B : Split Ω J) (P Q : State Ω I)

def cell (j : J) := {ω | B.label ω = j}

omit [Fintype J] in
theorem cell_measurable (j : J) : MeasurableSet (B.cell j) := B.measurable j

omit [Fintype J] in
theorem disjoint : Pairwise (Function.onFun Disjoint B.cell) := fun _ _ h =>
  Set.disjoint_left.mpr fun _ hi hj => h ((Eq.symm hi).trans hj)

omit [Fintype J] in
theorem cover : (⋃ j, B.cell j) = Set.univ :=
  Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr ⟨B.label ω,rfl⟩

theorem sum : ∑ j, P.op (B.cell j) = P.op Set.univ := by
  have h := VectorMeasure.of_disjoint_iUnion (v := P.op) B.cell_measurable B.disjoint
  rwa [B.cover,tsum_fintype,eq_comm] at h

theorem sum_weight : ∑ j, P.weight (B.cell j) = P.total := by
  simp_rw [State.total,State.weight_pair]
  rw [← map_sum,B.sum]

def variation := ∑ j, traceNorm (P.op (B.cell j) - Q.op (B.cell j)) / 2

end Split

namespace Test
variable (D : Test Ω I J) (P : State Ω I) {K : Y → State Ω I}

def value := ∑ j, pairL (D.ask j) (P.op (D.split.cell j))

def other : Test Ω I J :=
  ⟨D.split,fun j => 1-D.ask j,fun j => sub_nonneg.mpr (D.hi j),
    fun j => sub_le_self _ (D.lo j)⟩

theorem nonneg : 0 ≤ D.value P :=
  sum_nonneg fun j _ => (Complex.nonneg_iff.mp (Block.Registers.trace_positive
    (D.lo j) (P.positive _ (D.split.measurable j)))).1

theorem complementary : D.other.value P = P.total - D.value P := by
  rw [← D.split.sum_weight P,value,value,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [State.weight_pair]
  exact pair_sub_left 1 (D.ask j) _

theorem bound : D.value P ≤ P.total := by
  have h := D.other.nonneg P
  rwa [D.complementary,sub_nonneg] at h

theorem point (ω : Ω) (A : Mat I) (ha : 0 ≤ A) :
    D.value (State.point ω A ha) = pairL (D.ask (D.split.label ω)) A := by
  rw [value,sum_eq_single (D.split.label ω)]
  · rw [State.point,VectorMeasure.dirac_apply_of_mem (D.split.cell_measurable (D.split.label ω))
      (show ω ∈ D.split.cell (D.split.label ω) from rfl)]
  · intro j _ hj
    rw [State.point,VectorMeasure.dirac_apply_of_notMem
      (show ω ∉ D.split.cell j from Ne.symm hj),map_zero]
  exact fun h => False.elim (h (mem_univ _))

#print axioms complementary
#print axioms point

end Test
end Cq
end QuantumLearning.Control
