import LearnBridgeShiftProduct
import LearnBridgePairing

/-!
# Finite signed-translation witnesses for the product-test inequality
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace QuantumLearning.ProductTest.Sharp

variable {n : ℕ} {I : Type*} [DecidableEq I] [Fintype I] [AddGroup I]

def initial (I : Type*) [Fintype I] : V I := WithLp.toLp 2 (fun _ => level I)
def finalVec (I : Type*) [DecidableEq I] [AddGroup I] : V I := EuclideanSpace.single 0 1

omit [DecidableEq I] in
theorem initial_one : ‖initial I‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp [initial, Real.norm_eq_abs, level_sq, h]

theorem final_one : ‖finalVec I‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, finalVec, EuclideanSpace.inner_single_left]
  simp

omit [DecidableEq I] in
theorem flat_run (x : Fin n → X I) (i : I) :
    |run (chain I n) (initial I) x i| = level I := by
  induction n generalizing i with
  | zero =>
    rw [run]
    exact abs_of_pos level_pos
  | succ n ih =>
    rw [run]
    change |shift (x 0) (run (chain I n) (initial I) (Fin.tail x)) i| = _
    rw [shift_entry, abs_mul, pm_abs, one_mul]
    exact ih _ _

def table (I : Type*) [AddGroup I] [Fintype I] [DecidableEq I] (n : ℕ) :=
  coefficient (chain I n) (finalVec I) (initial I)

theorem table_abs (x : Fin n → X I) : |table I n x| = level I := by
  rw [table, coefficient, finalVec, EuclideanSpace.inner_single_left]
  simp [flat_run]

variable [MeasurableSpace I] [MeasurableSingletonClass I]

def law (I : Type*) [MeasurableSpace I] [Fintype I] [DecidableEq I] (n : ℕ) :=
  fun _ : Fin n => uniform (X I)

theorem table_one (I : Type*) [DecidableEq I] [AddGroup I] [Fintype I] [MeasurableSpace I]
    (n : ℕ) : oneNorm (law I n) (table I n) = level I := by
  unfold oneNorm
  simp_rw [table_abs]
  unfold law
  simp [Measure.real]

theorem table_iota (I : Type*) [DecidableEq I] [AddGroup I] [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (n : ℕ) : iota (law I n) (table I n) ≤ level I ^ n := by
  apply iota_le
  intro g hg
  unfold pairing law
  rw [law_product]
  simp_rw [law_uniform]
  have hh := score_bound (finalVec I) (initial I) (g := g) (fun i => (hg i).2)
  rw [initial_one, final_one, mul_one, mul_one] at hh
  exact hh

#print axioms table_one
#print axioms table_iota

end QuantumLearning.ProductTest.Sharp
