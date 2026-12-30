import LearnBridgeSeqQuantum

/-!
# Dominated convergence of quantum score differences under a fixed instrument law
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

theorem mixture (K : X → Y → State Ω I) (hK : ∀ x, State.Bundle ν (K x))
    (h : ∀ y, Uniform z (fun x => K x y))
    {w : Y → ℝ} (hw : Integrable w ν)
    (hb : ∀ x y, (K x y).total ≤ w y) :
    Uniform z (fun x => (hK x).mix) := by
  refine Uniform.of_varying fun i j hi hj D => ?_
  let f := fun n y => (D n).ask.value (K (z (i n)) y) - (D n).ask.value (K (z (j n)) y)
  have hm (n) : AEStronglyMeasurable (f n) ν :=
    (((D n).ask.integrable (hK _)).sub ((D n).ask.integrable (hK _))).aestronglyMeasurable
  have he (n : ℕ) (y : Y) : ‖f n y‖ ≤ w y := by
    have hle (x) := ((D n).ask.bound (K x y)).trans (hb x y)
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, (sub_le_self _ ((D n).ask.nonneg _)).trans (hle (z (i n)))⟩
    unfold f
    linarith [hle (z (j n)),(D n).ask.nonneg (K (z (i n)) y)]
  have hd := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => 0) w hm hw
    (fun n => Eventually.of_forall (he n))
    (Eventually.of_forall fun y => (h y).varying hi hj D)
  have he' (n) : (∫ y, f n y ∂ν) =
      (D n).ask.value (hK (z (i n))).mix - (D n).ask.value (hK (z (j n))).mix := by
    rw [Test.mix,Test.mix,← integral_sub ((D n).ask.integrable (hK _))
      ((D n).ask.integrable (hK _))]
  simpa only [he',integral_zero] using hd

#print axioms mixture

end Subsequence
end QuantumLearning.Control.Cq
