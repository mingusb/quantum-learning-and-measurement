import LearnBridgeGaussianMinimax

/-!
# The first-moment grid with harmonic baseline powers
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick
open scoped Classical
open Wick.Readout
variable {i : ι} {z z' : Line}
variable {J : ℕ} {T : Tuning M G} {c : ℝ}

namespace Packing

theorem log_step (hj : 0 < x) :
    Real.log (x+1) - Real.log x ≤ 1/x := by
  rw [← Real.log_div (by positivity) hj.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

theorem harmonic (J : ℕ) : Real.log ((J:ℝ)+1) ≤ ∑ j : Fin J, 1 / ((j.val:ℝ)+1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_add,Nat.cast_one]
    linarith [log_step (show (0:ℝ) < J+1 by positivity)]

def baseline (M : ℝ) (j : Fin J) := low M 1 / ((j.val:ℝ)+1)

theorem baseline_sum (hm : 0 < M) (J : ℕ) :
    low M 1 * Real.log ((J:ℝ)+1) ≤ ∑ j : Fin J, baseline M j := by
  refine (mul_le_mul_of_nonneg_left (harmonic J) (low_pos hm _).le).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by unfold baseline; ring

theorem first_profile (j : Fin J) :
    profile 1 (freq (grid j)) ≤ ((j.val:ℝ)+1) * profile 1 (freq 1) := by
  simp only [profile,Real.rpow_one,abs_of_nonneg (freq_nonneg (grid_positive j).le),
    abs_of_nonneg (freq_nonneg (zero_le_one : (0:ℤ) ≤ 1))]
  unfold freq grid
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) j.val]

theorem baseline_pos (hm : 0 < M) (j : Fin J) : 0 < baseline M j :=
  div_pos (low_pos hm _) (by positivity)

theorem baseline_budget (hm : 0 < M) (j : Fin J) :
    baseline M j * profile 1 (freq (grid j)) ≤ M/2 := by
  refine (mul_le_mul_of_nonneg_left (first_profile j) (baseline_pos hm j).le).trans_eq ?_
  rw [← mul_assoc,baseline,div_mul_cancel₀ _ (by positivity),low_exact]

#print axioms harmonic
#print axioms baseline_sum
#print axioms baseline_budget

end Packing
end Lines
end QuantumLearning.Stationary
