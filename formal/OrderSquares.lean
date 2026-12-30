import OrderNecessary

/-!
# The two circuits at either value of the last input
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {a b c r : ℝ}

def energy (a b c r x y u v : ℝ) :=
  a*x^2 + b*y^2 + c*(u^2+v^2) + 2*r*(x-y)*(u+v)

theorem isolated (q : Slice a b c r) (h : a*b=0) : r = 0 := by
  rcases (add_nonneg q.left q.pair).eq_or_lt with hs|hs
  · exact q.zero hs.symm
  have hh := q.cone
  rw [h,zero_mul] at hh
  have hr := nonpos_of_mul_nonpos_right hh (by linarith : 0 < 2*(a+b))
  nlinarith

theorem energy_nonneg (q : Slice a b c r) (x y u v : ℝ) :
    0 ≤ energy a b c r x y u v := by
  rcases (mul_nonneg q.left q.pair).eq_or_lt with h|h
  · rw [isolated q h.symm, energy]
    have ha := q.left
    have hb := q.pair
    have hc := q.middle
    simp only [mul_zero, zero_mul,add_zero]
    positivity
  have hs : 0 ≤ a*b*c-2*(a+b)*r^2 := sub_nonneg.mpr q.cone
  have ht : 0 ≤ a*b*c := mul_nonneg h.le q.middle
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(a*b) by positivity)
  rw [show 2*(a*b)*energy a b c r x y u v =
      2*b*(a*x+r*(u+v))^2 + 2*a*(b*y-r*(u+v))^2 +
      (a*b*c-2*(a+b)*r^2)*(u+v)^2 + (a*b*c)*(u-v)^2 by unfold energy; ring]
  have ha := q.left
  have hb := q.pair
  positivity

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.isolated
#print axioms Phase.ThreeCalls.energy_nonneg

