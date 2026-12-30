import StopBridgeStoppedRisk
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

open Carry

def declaredPrecision (m : ℕ) (s : Schedule) := (attempts m:ℝ) * s.H

theorem precision_eq (m : ℕ) (s : Schedule) :
    precision m s = declaredPrecision m s * s.H := by
  rw [precision,declaredPrecision,sq,mul_assoc]

namespace Stage
variable (h : Stage m s)
include h

theorem declared_pos : 0 < declaredPrecision m s :=
  mul_pos (Nat.cast_pos.mpr h.n_pos) s.positive

theorem precision_le : declaredPrecision m s ≤ precision m s := by
  rw [precision_eq]
  exact le_mul_of_one_le_right h.declared_pos.le h.H_ge

theorem scaled : precision m s ≤ m * Real.log m ^ 2 := by
  have hn : (attempts m:ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m 4
  exact mul_le_mul hn (pow_le_pow_left₀ s.positive.le h.high 2)
    (sq_nonneg _) (Nat.cast_nonneg _)

theorem scale_square : precision m s ≤ (m:ℝ)^2 := by
  have hl : 1 ≤ Real.log m := by linarith [h.logs]
  have ht := (pow_le_pow_left₀ (by positivity) h.sqrt_bound 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg m))
  rw [← pow_mul] at ht
  refine h.scaled.trans ?_
  rw [sq (m:ℝ)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hl (by decide)).trans ht)
    (Nat.cast_nonneg _)

theorem pilot_tail : pilotCost m + tailBound m ≤ 5 / (m:ℝ)^4 := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.pos
  have hp := h.real_pos
  refine (add_le_add (le_refl _) (tailBound_pow (by linarith [h.logs]))).trans ?_
  rw [pilotCost,← one_div]
  refine (add_le_add (le_refl _) (one_div_le_one_div_of_le
    (by positivity : 0 < (m:ℝ)^4) (pow_le_pow_right₀ hm (by decide)))).trans_eq ?_
  rw [← add_div]
  norm_num

theorem penalty_bound : penalty m * precision m s ≤
    10^20 / Real.log m ^ 8 + π^2 * (5 / (m:ℝ)^2) := by
  have hm := h.real_pos
  have hl := h.log_pos
  rw [penalty,add_mul,mul_assoc (π^2)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  · refine (mul_le_mul_of_nonneg_left h.scaled (miss_nonneg m)).trans_eq ?_
    rw [miss]
    field_simp
  exact (mul_le_mul h.pilot_tail h.scale_square (precision_pos h).le
    (by positivity)).trans_eq (by field_simp)

#print axioms scale_square
#print axioms pilot_tail
#print axioms penalty_bound
end Stage
end QuantumLearning.StopBridge.Circle
