import DustTally

/-!
# Exact integration of the square of a cubic impulse on a panel
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem unit_monomial (n x : ℝ) (k : ℕ) :
    (∫ s : ℝ in 0..1, (n-s)*x*s^k) = x*(n/((k:ℝ)+1)-1/(k+2:ℝ)) := by
  have he : (fun s : ℝ => (n-s)*x*s^k) = fun s => n*x*s^k - x*s^(k+1) := by
    funext s
    rw [pow_succ]
    ring
  have ht (y : ℝ) (j : ℕ) : IntervalIntegrable (fun s => y*s^j) volume (0:ℝ) 1 :=
    (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _
  rw [he,intervalIntegral.integral_sub (ht _ _) (ht _ _)]
  simp only [intervalIntegral.integral_const_mul,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_one]
  rw [show (k:ℝ)+1+1=k+2 by ring]
  ring

theorem cubic_squared (n p a b c : ℝ) :
    (∫ s : ℝ in 0..1, (n-s)*(p+a*s+b*s^2+c*s^3)^2) =
      (p^2)*(n/1-1/2) +
      (2*p*a)*(n/2-1/3) +
      (a^2+2*p*b)*(n/3-1/4) +
      (2*a*b+2*p*c)*(n/4-1/5) +
      (b^2+2*a*c)*(n/5-1/6) +
      (2*b*c)*(n/6-1/7) +
      (c^2)*(n/7-1/8) := by
  have h (x : ℝ) (k : ℕ) : IntervalIntegrable (fun s => (n-s)*x*s^k) volume (0:ℝ) 1 :=
    (show Continuous (fun s : ℝ => (n-s)*x*s^k) by fun_prop).intervalIntegrable _ _
  have he : (fun s : ℝ => (n-s)*(p+a*s+b*s^2+c*s^3)^2) = fun s =>
      (n-s)*(p^2)*s^0 +
      (n-s)*(2*p*a)*s^1 +
      (n-s)*(a^2+2*p*b)*s^2 +
      (n-s)*(2*a*b+2*p*c)*s^3 +
      (n-s)*(b^2+2*a*c)*s^4 +
      (n-s)*(2*b*c)*s^5 +
      (n-s)*(c^2)*s^6 := by funext s; ring
  rw [he,
      intervalIntegral.integral_add ((((((h (p^2) 0).add (h (2*p*a) 1)).add (h (a^2+2*p*b) 2)).add (h (2*a*b+2*p*c) 3)).add (h (b^2+2*a*c) 4)).add (h (2*b*c) 5)) (h (c^2) 6),
      intervalIntegral.integral_add (((((h (p^2) 0).add (h (2*p*a) 1)).add (h (a^2+2*p*b) 2)).add (h (2*a*b+2*p*c) 3)).add (h (b^2+2*a*c) 4)) (h (2*b*c) 5),
      intervalIntegral.integral_add ((((h (p^2) 0).add (h (2*p*a) 1)).add (h (a^2+2*p*b) 2)).add (h (2*a*b+2*p*c) 3)) (h (b^2+2*a*c) 4),
      intervalIntegral.integral_add (((h (p^2) 0).add (h (2*p*a) 1)).add (h (a^2+2*p*b) 2)) (h (2*a*b+2*p*c) 3),
      intervalIntegral.integral_add ((h (p^2) 0).add (h (2*p*a) 1)) (h (a^2+2*p*b) 2),
      intervalIntegral.integral_add (h (p^2) 0) (h (2*p*a) 1)]
  simp only [unit_monomial]
  norm_num

theorem cost_formula (n p a b c : ℤ) :
    (∫ s : ℝ in 0..1, ((n:ℝ)-s)*((p:ℝ)+a*s+b*s^2+c*s^3)^2) =
      (cost n p a b c:ℝ)/840 := by
  rw [cubic_squared,cost]
  push_cast
  ring

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.unit_monomial
#print axioms QuantumLearning.Receiver.Grain.cubic_squared
#print axioms QuantumLearning.Receiver.Grain.cost_formula

