import LearnBridgePlanGlobal

/-!
# Two Markov bounds for the uncapped plan
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

namespace Book
variable (R : Book ι M G)

variable {β ε : ℝ}

def multiple (T : Tuning M G) (ι : Type) [Fintype ι] (s β : ℝ) (j : ℕ) :=
  Board.inflate β (max 1 (Gate.fullCost T ι s j))

def chargeFactor (T : Tuning M G) (ι : Type) [Fintype ι] (s β : ℝ) (j : ℕ) :=
  Board.inflate β (max 1 (Billing.constant T ι s j))

theorem multiple_pos (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ)
    (hb : 0 < β) (j : ℕ) : 0 < multiple T ι s β j :=
  Board.inflate_pos hb (zero_lt_one.trans_le (le_max_left _ _))

theorem chargeFactor_pos (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ)
    (hb : 0 < β) (j : ℕ) : 0 < chargeFactor T ι s β j :=
  Board.inflate_pos hb (zero_lt_one.trans_le (le_max_left _ _))

def limit (β : ℝ) (j : ℕ) :=
  taps R.B (chargeFactor R.T ι R.s β j * gross R.B R.s R.δ R.J R.N)

variable [Nonempty ι]

theorem limit_event (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2*j)) (hb : 0 < β) :
    (R.law P).avg (fun w => mark (R.limit β j < R.total w)) ≤ β/3 := by
  have ht := gross_pos R.B R.s hd.accuracy R.J R.N
  have hz : 0 < max 1 (Billing.constant R.T ι R.s j) := zero_lt_one.trans_le (le_max_left _ _)
  refine Board.estimate_event _ hb hz ht (fun w => mul_nonneg R.B.contrast.le (Nat.cast_nonneg (R.total w)))
    ?_ ((R.allocation hp hd hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le))
  intro w hw
  rw [mul_comm R.B.κ]
  exact (taps_ge _ _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt hw)) R.B.contrast.le)

theorem loss_event (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2*j)) (hb : 0 < β) :
    (R.law P).avg (fun w => mark (multiple R.T ι R.s β j * R.δ^(2*j) <
      R.score P (2*j) (R.read w))) ≤ β/3 := by
  have ht := pow_pos hd.accuracy (2*j)
  have hz : 0 < max 1 (Gate.fullCost R.T ι R.s j) := zero_lt_one.trans_le (le_max_left _ _)
  exact Board.estimate_event _ hb hz ht (fun w => R.score_nn P (2*j) (R.read w))
    (fun _ h => h.le) ((R.risk hp hd hj).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le))

#print axioms limit_event
#print axioms loss_event

end Book

end Plan
end Dark
end QuantumLearning.Stationary
