import ReceiverCoupledCases

/-!
# A bound on any new orientation using the error in the retained orientation
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def shifted (w q : Fit) : Direction := ⟨1,-w.1-q.1,-w.2-q.2⟩

def magnitude (w : Fit) (p : Point) (e : Fit) :=
  Real.sqrt ((p.dx w+e.1)^2+(p.dy w+e.2)^2)

theorem projection_bound (z : Axis) (w q : Fit) (p : Point) (e : Fit) :
    |projection z (perturbed p q e) (shifted w q)| ≤ magnitude w p e := by
  have he : projection z (perturbed p q e) (shifted w q) =
      z.x*(p.dx w+e.1)+z.y*(p.dy w+e.2) := by
    simp only [projection,perturbed,shifted,Point.dx,Point.dy]
    ring
  rw [he]
  exact axis_support _ _ _

theorem tangent (w : Fit) (p : Point) (e : Fit) :
    p.length w * correction (p.along w) e = p.dx w*e.1+p.dy w*e.2 := by
  by_cases h : p.length w = 0
  · have he := p.length_sq w
    rw [h] at he
    have hx : p.dx w = 0 := by nlinarith only [he,sq_nonneg (p.dy w)]
    have hy : p.dy w = 0 := by nlinarith only [he,sq_nonneg (p.dx w)]
    simp only [h,hx,hy,zero_mul,add_zero]
  · simp only [correction,Point.along]
    field_simp

theorem distance_error (w : Fit) (p : Point) {e : Fit} {ε : ℝ} (he : within ε e) :
    |correction (p.along w) e| ≤ ε ∧
    magnitude w p e ^ 2 ≤ p.length w ^ 2 + 2*p.length w*correction (p.along w) e + ε^2 := by
  refine ⟨(axis_support _ _ _).trans he,?_⟩
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt (by positivity)] at h
  rw [magnitude,Real.sq_sqrt (by positivity),p.length_sq]
  linarith only [h,tangent w p e]

theorem loose_edge {a c L ε x y : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (he : 0 ≤ ε)
    (hx : |x| ≤ ε) (hy : y^2 ≤ L^2+2*L*x+ε^2) :
    c*y ≤ c*L + a*x + (a+c)*ε := by
  have hy' : y ≤ L+ε := by
    apply le_of_sq_le_sq _ (add_nonneg hL he)
    linarith only [hy,mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hL]
  linarith only [mul_le_mul_of_nonneg_left hy' hc,mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ha]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.projection_bound
#print axioms QuantumLearning.Receiver.Robust.tangent
#print axioms QuantumLearning.Receiver.Robust.distance_error
#print axioms QuantumLearning.Receiver.Robust.loose_edge

