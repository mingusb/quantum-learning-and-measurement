import LearnBridgeCollisionCount

/-!
# Quantitative insensitivity to the microscopic representative
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh Probe Volterra
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {M : Bath E a} {r : Cells n m} {x : Times n}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {N : Bath F a}
variable {K : Letters q} {J : Letters p}

theorem collision_sum (R : ℝ) (m : ℕ) :
    HasSum (fun n => collisionCost R m (n+1)) (R^2 * Real.exp R / m) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one,
    show collisionCost R m (0+1) = 0 by norm_num [collisionCost], sub_zero]
  simp_rw [show ∀ n : ℕ, n+1+1 = n+2 from fun _ => rfl,collisionCost_shift]
  rw [show R^2 * Real.exp R / m = R^2/m * (1*Real.exp R) by ring]
  exact (majorant_sum 1 R).mul_left _

theorem averaged_partial (ha : 0 < a) (hT : 0 < T) (hm : 0 < m)
    (hd : oneBit T M N = 0) (n : ℕ) :
    partialGap T (M.averaged hT m) (N.averaged hT m) n ≤
      (6*a*T)^2 * Real.exp (6*a*T) / m := by
  have hs := collision_sum (6*a*T) m
  refine (sum_le_sum fun i _ => averaged_order ha hT hm (Nat.succ_pos i) hd).trans ?_
  exact (hs.summable.sum_le_tsum (range n)
    (fun _ _ => by unfold collisionCost; positivity)).trans_eq hs.tsum_eq

theorem representative_rate (ha : 0 < a) (hT : 0 < T) (hm : 0 < m)
    (hd : oneBit T M N = 0)
    (ht : Truncation T (M.averaged hT m) (N.averaged hT m) (2*δ)) :
    δ ≤ (6*a*T)^2 * Real.exp (6*a*T) / (2*m) := by
  let c := (6*a*T)^2 * Real.exp (6*a*T) / m
  have hh := (tendsto_const_nhds (x := c)).add (tailError_limit a T)
  rw [add_zero] at hh
  have hc : 2*δ ≤ c := ge_of_tendsto' hh fun n =>
    (ht n).trans (add_le_add_left (averaged_partial ha hT hm hd n) _)
  rw [show (6*a*T)^2 * Real.exp (6*a*T) / (2*m) = c/2 by unfold c; ring]
  linarith

#print axioms collision_sum
#print axioms averaged_partial
#print axioms representative_rate

end QuantumLearning.Control
