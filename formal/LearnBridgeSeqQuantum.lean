import LearnBridgeSeqDetector
import LearnBridgeCqContinuous

/-!
# Cauchy tests on a classical record and finite quantum output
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

structure Reading (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I] where
  J : Type
  [finiteJ : Fintype J]
  ask : Test Ω I J

attribute [instance] Reading.finiteJ

def Uniform (z : ℕ → X) (Q : X → State Ω I) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ D : Reading Ω I,
    |D.ask.value (Q (z n)) - D.ask.value (Q (z m))| < ε

def Half (z : ℕ → X) (Q : X → State Ω I) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, half (Q (z n)) (Q (z m)) < ε

theorem Uniform.half (h : Uniform z Q) (ht : ∀ x, (Q x).total = 1) : Half z Q := by
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  refine ⟨N,fun n hn m hm => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  refine half_le _ _ ((ht _).trans (ht _).symm) (half_pos he).le fun J fJ D => ?_
  exact (hN n hn m hm ⟨J,D⟩).le

theorem Uniform.varying (h : Uniform z Q) {i j : ℕ → ℕ}
    (hi : ∀ n, n ≤ i n) (hj : ∀ n, n ≤ j n)
    (D : ℕ → Reading Ω I) :
    Tendsto (fun n => (D n).ask.value (Q (z (i n))) - (D n).ask.value (Q (z (j n))))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := h ε he
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq,sub_zero]
  exact hN _ (hn.trans (hi n)) _ (hn.trans (hj n)) _

theorem Uniform.of_varying (h : ∀ i j : ℕ → ℕ, (∀ n, n ≤ i n) → (∀ n, n ≤ j n) →
    ∀ D : ℕ → Reading Ω I, Tendsto
      (fun n => (D n).ask.value (Q (z (i n))) - (D n).ask.value (Q (z (j n))))
        atTop (𝓝 0)) :
    Uniform z Q := by
  by_contra hh
  unfold Uniform at hh
  push Not at hh
  obtain ⟨ε,he,hN⟩ := hh
  choose i hi j hj D hf using hN
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (h i j hi hj D) ε he).exists
  rw [Real.dist_eq,sub_zero] at hn
  exact (not_lt.mpr (hf n)) hn

#print axioms Uniform.half
#print axioms Uniform.of_varying

end Subsequence
end QuantumLearning.Control.Cq
