import LearnBridgeBillTariff

/-!
# Combined uniform expected cost of every prescribed preparation
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Billing
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}

def constant (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  Gate.sweepCost T ι s j + multiplier T ι * frameCost M s

variable [Nonempty ι]

theorem constant_nn (T : Tuning M G) (hm : 0 ≤ M) (hs : 0 < s) (j : ℕ) :
    0 ≤ constant T ι s j :=
  add_nonneg (Gate.sweepCost_nn T hm hs j)
    (mul_nonneg (multiplier_nn _ _) (frameCost_nn hm hs))

def mean (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s δ : ℝ) (N J : ℕ) :=
  Gate.sweep B T P s δ N J + ∑ ℓ ∈ range (J+1), ∑ a, charges B T P s δ N J ℓ a

theorem all_charges (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (hj : Project.Strong s (2*j)) (N : ℕ) :
    mean B T P s δ N J ≤ constant T ι s j * gross B s δ J N := by
  rw [mean,constant,add_mul,mul_assoc (multiplier _ _)]
  refine add_le_add (Gate.expense B T hp hd hj N) ?_
  refine (sum_le_sum fun ℓ hℓ => sum_le_sum fun a _ =>
    per_mode B T P hd N (Nat.le_of_lt_succ (mem_range.mp hℓ)) a).trans ?_
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left (total B hp hd N) (multiplier_nn _ _)

#print axioms all_charges

end Billing
end Dark
end QuantumLearning.Stationary
