import LearnBridgeGateDesign

/-!
# All measured coordinates together have the stated expected power accuracy
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0:ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}
variable {steps : Fin (L+1) → ℕ}

def fullCost (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  riskCost T ι s j * (4*geom 1 + Project.thresholdCost ι M s (2*j) +
    Project.bandCost T ι s j * geom 1 + Reporting.correctionCost T ι j)

variable [Nonempty ι]

theorem combined (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (N : ℕ) (hj : Project.Strong s (2*j)) :
    ∑ ℓ ∈ range (J+1), ∑ a : Project.Index ℓ, riskMode B T P s δ N J j a ≤
      fullCost T ι s j * δ^(2*j) := by
  have hj' := (hj.exponent hd.positive).1
  refine (sum_le_sum fun ℓ hℓ => sum_le_sum fun a _ => one_mode B T hp hd N
    (by omega : 1 ≤ j) (Nat.le_of_lt_succ (mem_range.mp hℓ)) a).trans ?_
  simp only [← mul_sum,sum_add_distrib]
  rw [fullCost,mul_assoc (riskCost _ _ _ _),add_mul,add_mul,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (floor_sum hd (2*j)) (Project.threshold hp hd hj))
    (Project.risk_total B T hp hd hj)) (Reporting.total_correction T hp hj' δ J (N == 0)))
      (riskCost_nn T P.nonneg s j)

#print axioms combined

end Gate
end Dark
end QuantumLearning.Stationary
