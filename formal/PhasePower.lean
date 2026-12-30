import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The odd part of a pair of complex powers

Bounds for all budgets, including arbitrarily small distinguishability.
The simultaneous induction bounds the even and odd remainders with
constants chosen to avoid truncating the binomial series.
-/

noncomputable section
namespace QuantumLearning.Phase
open Complex

def evenPart (z : ℂ) (n : ℕ) := ((1+z)^n + (1-z)^n)/2
def oddPart (z : ℂ) (n : ℕ) := ((1+z)^n - (1-z)^n)/2

private theorem advance_even (z : ℂ) (n : ℕ) :
    evenPart z (n+1) - 1 =
    (evenPart z n - 1) + z * (oddPart z n - (n:ℂ)*z) + (n:ℂ)*z^2 := by
  simp only [evenPart, oddPart, pow_succ]
  ring

private theorem advance_odd (z : ℂ) (n : ℕ) :
    oddPart z (n+1) - ((n+1 : ℕ):ℂ)*z =
    (oddPart z n - (n:ℂ)*z) + z * (evenPart z n - 1) := by
  simp only [evenPart, oddPart, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem rates (n u : ℝ) (hn : 1 ≤ n) (hu : 0 ≤ u) (h : (n-1)*u ≤ 3/5) :
    (8/15)*n*(n-1)*u^2 + u * ((8/45)*n*(n-1)^2*u^3) + n*u^2 ≤
        (8/15)*(n+1)*(n+1-1)*u^2 ∧
    (8/45)*n*(n-1)^2*u^3 + u * ((8/15)*n*(n-1)*u^2) ≤
        (8/45)*(n+1)*(n+1-1)^2*u^3 := by
  have hn' : 0 ≤ n := by linarith
  have hs : ((n-1)*u)^2 ≤ (3/5:ℝ)^2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hu) h 2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ n*u^2 by positivity),
      show 0 ≤ n*u^2 by positivity]
  · linarith only [show 0 ≤ n*u^3 by positivity]

/-- A uniform bound for each of the two remainders. -/
theorem power_bounds (z : ℂ) (n : ℕ) (hn : 1 ≤ n) (h : ((n:ℝ)-1)*‖z‖ ≤ 3/5) :
    ‖evenPart z n - 1‖ ≤ (8/15:ℝ)*n*(n-1:ℝ)*‖z‖^2 ∧
    ‖oddPart z n - (n:ℂ)*z‖ ≤ (8/45:ℝ)*n*(n-1:ℝ)^2*‖z‖^3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [evenPart, oddPart, pow_one, Nat.cast_one]
    rw [show ((1+z)+(1-z))/2 - 1 = 0 by ring, show ((1+z)-(1-z))/2 - 1*z = 0 by ring]
    simp
  | succ n hn ih =>
    have h' : ((n:ℝ)-1)*‖z‖ ≤ 3/5 := by
      push_cast at h
      linarith [norm_nonneg z]
    obtain ⟨ha, hb⟩ := ih h'
    obtain ⟨hc, hd⟩ := rates n ‖z‖ (by exact_mod_cast hn) (norm_nonneg _) h'
    rw [advance_even, advance_odd]
    push_cast
    constructor
    · refine le_trans (norm_add_le _ _) (le_trans ?_ hc)
      refine add_le_add (le_trans (norm_add_le _ _) ?_) ?_
      · rw [norm_mul]
        exact add_le_add ha (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      · simp [norm_pow]
    · refine le_trans (norm_add_le _ _) (le_trans ?_ hd)
      rw [norm_mul]
      exact add_le_add hb (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

#print axioms QuantumLearning.Phase.power_bounds

/-- The linear term can lose at most a fraction t²/10. -/
theorem odd_lower (z : ℂ) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : t ≤ 4/5)
    (hz : ((n:ℝ)-1)*‖z‖ ≤ 3*t/4) :
    (n:ℝ)*‖z‖*(1-t^2/10) ≤ ‖oddPart z n‖ := by
  have h := (power_bounds z n hn (by linarith)).2
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg z)) hz 2
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ (n:ℝ)*‖z‖ by positivity)
  have hd := norm_sub_norm_le ((n:ℂ)*z) (oddPart z n)
  rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at hd
  linarith only [hd,h,hm]

/-- Retaining the midpoint and the half difference separately avoids
dividing by the difference between the candidates. -/
theorem power_lower (c h : ℂ) (n : ℕ) (hn : 1 ≤ n) (hc : 0 < ‖c‖)
    (t : ℝ) (ht : t ≤ 4/5) (hh : ((n:ℝ)-1)*‖h‖ ≤ 3*t/4*‖c‖) :
    (n:ℝ)*‖h‖*‖c‖^(n-1)*(1-t^2/10) ≤ ‖(c+h)^n-(c-h)^n‖/2 := by
  have hz : ((n:ℝ)-1)*‖h/c‖ ≤ 3*t/4 := by
    rw [norm_div, ← mul_div_assoc, div_le_iff₀ hc]
    exact hh
  have hbound := mul_le_mul_of_nonneg_left (odd_lower _ n hn _ ht hz) (pow_nonneg hc.le n)
  have cn : c ≠ 0 := norm_pos_iff.mp hc
  have hp : c^n * oddPart (h/c) n = ((c+h)^n-(c-h)^n)/2 := by
    rw [oddPart, ← mul_div_assoc, mul_sub, ← mul_pow, ← mul_pow]
    rw [show c*(1+h/c) = c+h by field_simp, show c*(1-h/c) = c-h by field_simp]
  have hpn := congrArg norm hp
  rw [norm_mul, norm_pow, norm_div, Complex.norm_ofNat] at hpn
  rw [hpn, norm_div] at hbound
  have pw : ‖c‖^n = ‖c‖^(n-1)*‖c‖ := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [pw] at hbound
  convert hbound using 1
  field_simp

#print axioms QuantumLearning.Phase.power_lower
end QuantumLearning.Phase
