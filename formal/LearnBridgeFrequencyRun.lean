import LearnBridgePilotFourth

/-!
# The two-batch record and exact preparation count at a single frequency
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout
open scoped Classical
variable {G : ℝ}

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}
open Calibration ProductTest Samples
variable {k m : ℕ}
variable [Nonempty ι] {A : ℝ}

instance batchFinite (ι : Type) [Fintype ι] (m : ℕ) : Fintype (Batch ι m) := by
  unfold Batch
  infer_instance

abbrev Record (ι : Type) (k : ℕ) (A : ℝ) :=
  Σ w : Outcomes k, Batch ι (repeats A w)

def run (k : ℕ) (A : ℝ) : Law (Record ι k A) :=
  joint (iid (coin (T.rate P n)) k) (fun w => T.batch P n (repeats A w))

def tickets (ι : Type) [Fintype ι] (A : ℝ) (w : Outcomes k) :=
  k + Fintype.card (Station ι) * repeats A w

def cost (w : Record ι k A) := tickets ι A w.1

def report (w : Record ι k A) := T.estimate (empirical w.2)

def loss (w : Record ι k A) := T.error P n w.2

omit [Nonempty ι] in
theorem loss_nonneg (w : Record ι k A) : 0 ≤ T.loss P n w :=
  T.error_nonneg P n w.2

omit [Nonempty ι] in
theorem report_loss (w : Record ι k A) :
    T.loss P n w = ∑ i, ∑ j, ‖T.report w i j - P.mode i j n‖^4 := rfl

theorem run_mean_cost (hk : 0 < k) (hA : 0 ≤ A) :
    (T.run P n k A).avg (fun w => (cost w : ℝ)) ≤
      k * (1 + Fintype.card (Station ι) * (2 + A * (T.amp^2 * P.both n))) := by
  rw [run,joint_avg]
  simp only [cost,tickets,Nat.cast_add,Nat.cast_mul,Law.const,Law.add,Law.left]
  have h := (repeats_mean (T.rate P n) hA hk).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (T.rate_upper P n) hA)) (Nat.cast_nonneg _))
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (Fintype.card (Station ι))))).trans_eq (by ring)

def varianceFactor (ι : Type) [Fintype ι] :=
  T.errorFactor ι * penalty (T.sensitivity ι)

theorem varianceFactor_nonneg (ι : Type) [Fintype ι] [Nonempty ι] :
    0 ≤ T.varianceFactor ι :=
  mul_nonneg (T.errorFactor_nonneg _) (penalty_pos (T.sensitivity_pos _)).le

theorem run_mean_loss (hk : 0 < k) (hA : 0 < A) :
    (T.run P n k A).avg (T.loss P n) ≤
      T.varianceFactor ι * (1/(A*k^2) + 1/(k:ℝ)^3) * P.both n := by
  rw [run,joint_avg]
  refine ((iid (coin (T.rate P n)) k).mono
    (fun w => T.expected_error P n (repeats_pos hk A w))).trans ?_
  rw [Law.left,varianceFactor]
  exact (mul_le_mul_of_nonneg_left
    (expected_fourth hk hA (T.sensitivity_pos ι) (P.both_nonneg n) (T.rate_lower P n))
    (T.errorFactor_nonneg _)).trans_eq (by ring)

#print axioms run_mean_cost
#print axioms run_mean_loss

end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
