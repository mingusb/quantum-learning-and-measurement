import ReceiverSchedule

/-!
# Directional support at a real two-polarization background fit
-/

noncomputable section
namespace QuantumLearning.Receiver

abbrev Fit := ℝ × ℝ

def Point.center (c : Point) : Fit := (c.x,c.y)
def probe (w : Fit) : Direction := ⟨1,-w.1,-w.2⟩

theorem probe_center (c : Point) : probe c.center = residual c := rfl

def Point.dx (p : Point) (w : Fit) : ℝ := p.x - w.1
def Point.dy (p : Point) (w : Fit) : ℝ := p.y - w.2
def Point.length (p : Point) (w : Fit) := Real.sqrt (p.dx w ^ 2 + p.dy w ^ 2)

theorem Point.length_nonneg (p : Point) (w : Fit) : 0 ≤ p.length w := Real.sqrt_nonneg _

theorem Point.length_sq (p : Point) (w : Fit) :
    p.length w ^ 2 = p.dx w ^ 2 + p.dy w ^ 2 := Real.sq_sqrt (by positivity)

theorem Axis.rate_probe (z : Axis) (p : Point) (w : Fit) :
    z.rate p (probe w) = z.x*p.dx w + z.y*p.dy w := by
  simp [Axis.rate,probe,Point.dx,Point.dy,sub_eq_add_neg]

theorem axis_support (z : Axis) (x y : ℝ) :
    |z.x*x + z.y*y| ≤ Real.sqrt (x^2+y^2) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right z.valid (add_nonneg (sq_nonneg x) (sq_nonneg y)),
    sq_nonneg (z.x*y - z.y*x)]

theorem Axis.maximum (z : Axis) (p : Point) (w : Fit) :
    |z.rate p (probe w)| ≤ p.length w := by
  rw [rate_probe]
  exact axis_support z _ _

def Point.along (p : Point) (w : Fit) : Axis where
  x := p.dx w / p.length w
  y := p.dy w / p.length w
  valid := by
    rw [div_pow,div_pow,← add_div,← p.length_sq]
    exact div_self_le_one _

theorem Point.aligned (p : Point) (w : Fit) :
    (p.along w).rate p (probe w) = p.length w := by
  rw [Axis.rate_probe,along]
  change p.dx w / p.length w * p.dx w + p.dy w / p.length w * p.dy w = _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← _root_.sq (p.dx w),← _root_.sq (p.dy w),← p.length_sq]
  by_cases h : p.length w = 0
  · rw [h,div_zero]
  · rw [_root_.sq,mul_div_cancel_right₀ _ h]

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.probe_center
#print axioms QuantumLearning.Receiver.Point.length_nonneg
#print axioms QuantumLearning.Receiver.Point.length_sq
#print axioms QuantumLearning.Receiver.Axis.rate_probe
#print axioms QuantumLearning.Receiver.axis_support
#print axioms QuantumLearning.Receiver.Axis.maximum
#print axioms QuantumLearning.Receiver.Point.aligned

