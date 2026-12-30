import CertFiniteTimeCap

/-!
# The attainable level-time product and the number of disjoint repetitions
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open Integrated.Cuts
open Integrated.Cuts.Resources (cost score)
open Real
variable {d S ε η : ℝ} {k n L t : ℕ}

theorem duration_scale (hd : 0 < d) (hk : 0 < k) (he : 0 < ε)
    (hd' : (k:ℝ) ≤ d) (he' : ε ≤ 1) :
    (duration d S ε n k:ℝ)*k*ε/d ≤ 2 := by
  have hb : (k:ℝ)*ε ≤ d :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) he').trans hd'
  have hm : duration d S ε n k ≤ ⌈d/((k:ℝ)*ε)⌉₊ := min_le_right _ _
  have hl := (Nat.cast_le.mpr hm).trans (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ d/((k:ℝ)*ε))).le
  rw [div_le_iff₀ hd,mul_assoc,← le_div_iff₀ (by positivity : 0 < (k:ℝ)*ε)]
  refine hl.trans ?_
  have hh : 1 ≤ d/((k:ℝ)*ε) := (one_le_div (by positivity)).mpr hb
  rw [mul_div_assoc,two_mul]
  exact add_le_add le_rfl hh

theorem duration_covers (hk : 0 < k) :
    min (Risk.trimmed S n k) (d/ε) ≤ (duration d S ε n k:ℝ)*k := by
  have hp : 0 < (k:ℝ) := by positivity
  rw [duration,Nat.cast_min,min_mul_of_nonneg _ _ hp.le,Nat.cast_add,Nat.cast_one]
  apply min_le_min
  · rw [← div_le_iff₀ hp,add_comm]
    exact (Nat.lt_floor_add_one _).le
  · rw [← div_le_iff₀ hp,← div_mul_eq_div_div,mul_comm ε]
    exact Nat.le_ceil _

theorem rounds_size (ht : 0 < t) (hn : t ≤ n) :
    (n:ℝ) ≤ 2 * ((n/t:ℕ):ℝ)*t := by
  have h₁ := Nat.lt_div_mul_add (a:=n) ht
  have h₂ := Nat.mul_le_mul_right t (Nat.div_pos hn ht)
  have hh : n ≤ 2*(n/t)*t := by rw [two_mul,add_mul]; omega
  exact_mod_cast hh

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.duration_scale
#print axioms Phase.Certification.Finite.duration_covers
#print axioms Phase.Certification.Finite.rounds_size

