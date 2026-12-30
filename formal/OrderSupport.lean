import OrderShape

/-!
# Upper certificates with rational feasibility conditions
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

def average (G : QMatrix) := (tr8 lone G + tr8 rest G)/3

variable {a b c : ℝ} {t : ℂ}

theorem linear_cube (a b : ℝ) (t : ℂ) (G : QMatrix) :
    rp (shape true a b b t) (toC G) =
      a * tr8 ends G + 3*b * average G + t.re * gain true G := by
  rw [objective,average]
  push_cast
  ring

theorem check_parallel (q : Cube a b 0) (G : QMatrix) (U : ℚ)
    (h : tr8 ends G ≤ 2*U ∧ average G ≤ 2*U) :
    rp (shape true a b b 0) (toC G) ≤ (U : ℝ) := by
  rw [linear_cube,Complex.zero_re, zero_mul,add_zero]
  apply diagonal_bound q
  · simpa only [Rat.cast_mul, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h.1
  · simpa only [Rat.cast_mul, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h.2

theorem check_joint (q : Cube a b ‖t‖) (G : QMatrix) (U d e : ℚ)
    (h : |gain true G| ≤ 6*d ∧ e = average G - tr8 ends G + 2*d ∧
      0 < e ∧ d^2 ≤ (2*U-average G)*e) :
    rp (shape true a b b t) (toC G) ≤ (U : ℝ) := by
  rw [linear_cube]
  apply cube_bound q (Complex.abs_re_le_norm t) _ _ _ _ (d : ℝ) (e : ℝ)
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.1
    push_cast at m
    exact m
  · rw [h.2.1]
    push_cast
    rfl
  · exact_mod_cast h.2.2.1
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.2.2.2
    push_cast at m
    exact m

theorem check_fixed (q : Slice a b c ‖t‖) (G : QMatrix) (U x y : ℚ)
    (h : 0 ≤ 2*U-tr8 rest G/2 ∧
      (2*U-tr8 rest G/2)*x^2 ≤ 2*U-tr8 ends G ∧
      (2*U-tr8 rest G/2)*y^2 ≤ 2*U-tr8 lone G ∧
      |gain false G| ≤ 4*(2*U-tr8 rest G/2)*(x+y)) :
    rp (shape false a b c t) (toC G) ≤ (U : ℝ) := by
  rw [objective, show c * (tr8 rest G : ℝ) = 2*c*((tr8 rest G : ℝ)/2) by ring]
  apply slice_bound q (Complex.abs_re_le_norm t) _ _ _ _ _ (x : ℝ) (y : ℝ)
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.1
    push_cast at m
    exact m
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.2.1
    push_cast at m
    exact m
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.2.2.1
    push_cast at m
    exact m
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.2.2.2
    push_cast at m
    exact m

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.linear_cube
#print axioms Phase.ThreeCalls.check_parallel
#print axioms Phase.ThreeCalls.check_joint
#print axioms Phase.ThreeCalls.check_fixed

