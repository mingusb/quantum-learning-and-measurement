import FisherSLD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Symmetry coordinates for the three-call phase experiment
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

/-- The middle six populations have one common value when all three slots
can be permuted. The edge parameter is its complex modulus. -/
structure Cube (a b r : ℝ) : Prop where
  left : 0 ≤ a
  middle : 0 ≤ b
  edge : 0 ≤ r
  trace : a + 3*b = 1/2
  cone : 3*r^2 ≤ a*(b-2*r)

/-- Two middle orbits after choosing the final slot. -/
structure Slice (a b c r : ℝ) : Prop where
  left : 0 ≤ a
  pair : 0 ≤ b
  middle : 0 ≤ c
  edge : 0 ≤ r
  trace : a + b + 2*c = 1/2
  cone : 2*(a+b)*r^2 ≤ a*b*c
  zero : a+b = 0 → r = 0

variable {a b c r : ℝ}

theorem edge_cap (q : Cube a b r) : a + 3*r ≤ Real.sqrt (a/2) := by
  have h := Real.sq_sqrt (show 0 ≤ a/2 by linarith [q.left])
  nlinarith [Real.sqrt_nonneg (a/2), q.left, q.edge, q.cone,
    congrArg (fun x : ℝ => a*x) q.trace]

/-- A coherent choice of the last call divides a joint edge equally between
the two branches which can flip it. This includes the singular endpoints. -/
theorem recover_slices (q : Cube a b r) :
    ∃ d e, Slice a d e (3*r/2) ∧ d + 2*e = 3*b := by
  let s := Real.sqrt (a/2)
  have hs : s^2 = a/2 := Real.sq_sqrt (by linarith [q.left])
  have h₁ : a + 3*r ≤ s := edge_cap q
  have h₂ : s ≤ 1/2 := by nlinarith [q.trace, q.middle]
  have h₃ : 0 ≤ s-a := by linarith [q.edge]
  have h₄ : 0 ≤ (1/2-s)/2 := by linarith
  have h₅ : (3*r/2)^2 ≤ ((s-a)/2)^2 := by nlinarith [q.edge]
  have h₆ : 2*a*((1/2-s)/2) = (s-a)*(a+(s-a)) := by nlinarith
  refine ⟨s-a,(1/2-s)/2, ⟨q.left,h₃,h₄,by linarith [q.edge],by ring,?_,?_⟩,
    by linarith [q.trace]⟩
  · have hk := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*(a+(s-a)) by linarith [q.left])
    nlinarith only [hk, congrArg (fun x : ℝ => x*(s-a)) h₆]
  · intro h
    linarith [q.left,q.edge]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.edge_cap
#print axioms Phase.ThreeCalls.recover_slices

