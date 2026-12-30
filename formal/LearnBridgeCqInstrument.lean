import LearnBridgeCqClassical

/-!
# Recording a finite POVM as an ordinary terminal channel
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

open Matrix
namespace Register
variable [DecidableEq J]

variable (A : J → Mat (Ix H)) (hp : ∀ j, 0 ≤ A j) (ht : ∑ j, A j = 1)
include hp ht

def write (A : J → Mat (Ix H)) (hp : ∀ j, 0 ≤ A j) (ht : ∑ j, A j = 1) : Post H J where
  label := J × Ix H
  branch p := row (A p.1) p.1 p.2
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [fun j => complete (hp j) j]
    exact ht

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem written (X : Mat (Ix H)) :
    (write A hp ht).out X = Matrix.diagonal (fun j => (A j * X).trace) := by
  change (∑ p : J × Ix H, row (A p.1) p.1 p.2 * X * (row (A p.1) p.1 p.2)ᴴ) = _
  rw [Fintype.sum_prod_type]
  simp_rw [fun j => transfer (hp j) X j]
  exact Matrix.sum_single_eq_diagonal _

theorem readout (v : Joint E H) :
    (write A hp ht).out (density v) =
      Matrix.diagonal (fun j => ((reduced v (chart H (A j)) : ℝ) : ℂ)) := by
  rw [written]
  refine congrArg Matrix.diagonal (funext fun j => ?_)
  have h := Complex.nonneg_iff.mp (Block.Registers.trace_positive (hp j)
    (Density.positive v).nonneg)
  apply Complex.ext
  · exact Density.pair_reduced v (A j)
  exact h.2.symm

#print axioms written
#print axioms readout

end Register
end Cq
end QuantumLearning.Control
