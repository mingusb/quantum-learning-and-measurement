import LearnBridgeDirectPhysical

/-!
# Adaptive constant-field testing with an ideal receiver or a noisy detector
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct
open scoped Classical
open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

open Lines QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {G : ℝ}
  [Fintype X] (D : Setting H G) (A : Readout H F X)

variable {v w : ℝ≥0} {d : Option BinaryDevice}

theorem signal_kl [MeasurableSpace X] [MeasurableSingletonClass X]
    (hv : v ≠ 0) (hw : w ≠ 0) :
    klDiv (record (records D A (0,v))) (record (records D A (0,w))) ≤
      ENNReal.ofReal (charge v w) := by
  rw [factor,factor]
  exact process_price hv hw _

theorem signal_rate (G : ℝ) (d : Option BinaryDevice) (hv : v ≠ 0) (hw : w ≠ 0) :
    Rate (Physical G d) (0,v) (0,w) (access d * charge v w) := by
  have hc : 0 ≤ charge v w := by unfold charge;positivity
  intro Y _ P hP
  cases hP with
  | @ideal H' F' Y _ _ _ _ _ _ _ _ D' A' =>
    let : MeasurableSpace Y := ⊤
    let : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
    rw [access,one_mul]
    exact Paid.of_kl hc (signal_kl D' A' hv hw)
  | read D' A' B =>
    rw [access]
    apply Paid.of_kl (mul_nonneg B.contrast.le hc)
    rw [ENNReal.ofReal_mul B.contrast.le]
    exact (B.hidden_kl _ _).trans (mul_le_mul' le_rfl (signal_kl D' A' hv hw))

variable {I O : Type} {f : I → O → ℝ} {K : Line → I → ℝ} {r N : ℕ}

theorem signal_test (hv : v ≠ 0) (hw : w ≠ 0)
    (P : Policy (Physical G d) f r N K) (hf : ∀ i o, f i o ∈ Set.Icc (0:ℝ) 1) (i : I) :
    2*(K (0,v) i - K (0,w) i)^2 ≤ N*access d * charge v w := by
  rw [mul_assoc]
  exact (signal_rate G d hv hw).adaptive
    (mul_nonneg (access_pos d).le (by unfold charge;positivity)) P hf i

#print axioms signal_rate
#print axioms signal_test

end Direct
end QuantumLearning.Stationary.Info
