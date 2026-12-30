import ReceiverJacobiPanel

/-!
# The sign of the slope change in an entire block
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


structure Limits where
  l : ℤ
  u : ℤ

def checkOne (z : Limits) (fs : List Frame) : Bool :=
  fs.all Frame.ok && decide (0 < z.l) &&
  decide (bottom fs = z.l) && decide (ceiling fs = z.u)

def lo (r : Row) (z : Limits) := r.left * (z.l*unit)
def hi (r : Row) (z : Limits) := r.right * (z.u*unit)

def gain (w : Fit) (ps : List Sample) :=
  original w ps * (visibility ps.length * drift w ps)

variable {w : Fit} {r : Row} {fs : List Frame} {v : ℝ} {z : Limits}

theorem scale_gain (w : Fit) (ps : List Sample) :
    gain w ps = weight w ps * drift w ps * reference := by
  unfold gain weight original
  have hr := reference_pos.ne'
  field_simp

theorem block_gain (hw : Window storeFit.center storedRadius w) (hc : checkOne z fs = true)
    (h : Envelope w r (old (series v fs))) :
    lo r z * reference^2 ≤ gain w (series v fs) ∧ gain w (series v fs) ≤ hi r z * reference^2 := by
  simp only [checkOne,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨ha,hp⟩,hx⟩,hy⟩ := hc
  obtain ⟨hl,hu⟩ := block_read hw ha v
  rw [hx] at hl
  rw [hy] at hu
  have hr := reference_pos
  have hh : 0 ≤ (z.l:ℝ) * unit * reference := by unfold unit; positivity
  obtain ⟨hg,hc,hd⟩ := weight_bounds h
  have ha' := mul_le_mul hc hl hh hg
  have hb' := mul_le_mul hd hu (hh.trans hl) (hg.trans hd)
  rw [scale_gain,lo,hi]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right ha' hr.le,
    mul_le_mul_of_nonneg_right hb' hr.le]

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.scale_gain
#print axioms QuantumLearning.Receiver.Robust.Jacobi.block_gain

