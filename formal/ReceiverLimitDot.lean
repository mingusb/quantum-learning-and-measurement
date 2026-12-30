import ReceiverLimitAttain

/-!
# How closely a given final-readout axis agrees with the retained axis
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def Tick.centerDot (t : Tick) : ℤ := t.z.dot t.x - t.z.dot storeFit

def Tick.near (t : Tick) : Bool :=
  t.small && decide (t.x.sq storeFit ≤ (t.d:ℤ)^2) &&
    decide ((99999:ℤ)*(t.d+pad:ℕ)*unitScale + 100000*unitScale*(2*storedRadius) ≤
      100000*t.centerDot)

def Tick.valid (t : Tick) := t.small && (t.up || t.near)
def Pulse.valid (p : Pulse) := p.a.valid && p.b.valid && p.c.valid

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem central_dot (h : t.small = true) :
    (orient t h).rate t.x (probe storeFit.center) = t.centerDot / axisScale := by
  rw [orient,Point.orient_rate,probe_center]
  simp only [Point.coefficient,residual,Tick.centerDot,Point.dot]
  push_cast
  ring

theorem direction_identity (p : Point) (z : Axis) (w : Fit) :
    p.length w * (z.x*(p.along w).x + z.y*(p.along w).y) = z.rate p (probe w) := by
  rw [Axis.rate_probe]
  have h := tangent w p (z.x,z.y)
  simp only [correction] at h
  linarith only [h]

theorem projection_high (h : t.small = true) (w : Fit) :
    (t.x.along w).x*(orient t h).x + (t.x.along w).y*(orient t h).y ≤ 1 := by
  have hn := Real.sqrt_le_iff.mpr ⟨zero_le_one,
    show (orient t h).x^2 + (orient t h).y^2 ≤ (1:ℝ)^2 by simpa using (orient t h).valid⟩
  exact (le_abs_self _).trans ((axis_support _ _ _).trans hn)

theorem dot_lower (h : t.small = true) (hn : t.near = true) :
    99999/100000 * (t.d + (pad:ℝ)) + 2*storedRadius ≤
      (orient t h).rate t.x (probe storeFit.center) := by
  rw [central_dot h,le_div_iff₀ axisScale_pos]
  simp only [Tick.near,Bool.and_eq_true,decide_eq_true_eq] at hn
  have hw : (99999:ℝ)*(t.d+(pad:ℝ))*axisScale + 100000*axisScale*(2*storedRadius)
      ≤ 100000*(t.centerDot:ℝ) := by
    unfold axisScale
    exact_mod_cast hn.2
  linarith only [hw]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.central_dot
#print axioms QuantumLearning.Receiver.Robust.direction_identity
#print axioms QuantumLearning.Receiver.Robust.projection_high
#print axioms QuantumLearning.Receiver.Robust.dot_lower

