import StopBridgeSmallTurn
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

namespace Carry
variable {i j : ℕ}

def drift (m : ℕ) (s : Schedule) (x : ℝ) := 6 * |x|^2 * (length m:ℝ) * s.H

theorem drift_full (m : ℕ) (s : Schedule) (x : ℝ) :
    drift m s x * (length m:ℝ) = 6 * perturb m s x := by
  rw [drift,perturb]
  ring

theorem drift_reached (h : Stage m s) (hi : i ≤ s.R) (x : ℝ) :
    drift m s x * s.grid.b i ≤ 6 * perturb m s x := by
  rw [← drift_full]
  exact mul_le_mul_of_nonneg_left (reached h hi) (mul_nonneg (by positivity) s.positive.le)

theorem a_step (h : Stage m s) (hi : i < s.R) (ha : |A s x i| ≤ 2)
    (hy : |Y s x i| ≤ 2 * |x| * s.H) :
    |A s x (i+1) - 1| ≤ |A s x i - 1| + drift m s x * s.grid.width i := by
  have hh := s.grid.height_pos hi
  have hw := s.grid.width_pos hi
  rw [A_succ,show u s x i * A s x i - z s x i * Y s x i * s.grid.height i - 1 =
    (A s x i - 1) + ((u s x i - 1) * A s x i - z s x i * Y s x i * s.grid.height i) by ring]
  refine (abs_add_le _ _).trans (add_le_add (le_refl _) ((abs_sub _ _).trans ?_))
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hh,drift]
  have hp := s.positive
  refine (add_le_add (mul_le_mul (u_small h hi x) ha (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul (z_bound hi x) hy (abs_nonneg _) (by positivity))
      (height_le h hi) hh.le (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h.H_ge
    (show 0 ≤ s.grid.width i * (length m:ℝ) * |x|^2 by positivity)]

theorem y_step (hi : i < s.R) (ha : |A s x i| ≤ 2) :
    |Y s x (i+1)| ≤ |Y s x i| + 2 * |x| * (s.grid.width i * r s i) := by
  have hr := r_pos hi
  have hw := s.grid.width_pos hi
  rw [Y_succ]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hr]
  refine add_le_add (mul_le_of_le_one_left (abs_nonneg _) (u_bound _ _ _)) ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (z_bound hi x) hr.le)
    ha (abs_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms drift_reached
#print axioms a_step
#print axioms y_step
end Carry
end QuantumLearning.StopBridge.Circle
