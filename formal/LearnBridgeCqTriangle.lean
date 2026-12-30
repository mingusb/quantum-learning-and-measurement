import LearnBridgeCqTrace

/-!
# Symmetry and triangle inequality for the full output distance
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

variable (P Q R : State Ω I)

theorem half_symm (h : P.total = Q.total) : half P Q = half Q P := by
  apply le_antisymm
  · refine half_le _ _ h (nonneg _ _ h.symm) fun J hJ D => ?_
    rw [abs_sub_comm]
    exact D.le_half _ _ h.symm
  refine half_le _ _ h.symm (nonneg _ _ h) fun J hJ D => ?_
  rw [abs_sub_comm]
  exact D.le_half _ _ h

theorem half_triangle (hp : P.total = Q.total) (hq : Q.total = R.total) :
    half P R ≤ half P Q + half Q R := by
  refine half_le _ _ (hp.trans hq) (add_nonneg (nonneg _ _ hp) (nonneg _ _ hq))
    fun J hJ D => ?_
  exact (abs_sub_le _ (D.value Q) _).trans (add_le_add (D.le_half _ _ hp) (D.le_half _ _ hq))

#print axioms half_symm
#print axioms half_triangle

end Cq
end QuantumLearning.Control
