import ReceiverJacobiDot

/-!
# Signed interval arithmetic for the projected alternative waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {w : Fit} {t : Mark}

theorem corners {a b c u x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c*a ≤ y) (hd : c*b ≤ y)
    (he : y ≤ u*a) (hf : y ≤ u*b) :
    c*x ≤ y ∧ y ≤ u*x := by
  constructor
  · rcases le_total 0 c with h|h
    · exact (mul_le_mul_of_nonneg_left hb h).trans hd
    · exact (mul_le_mul_of_nonpos_left ha h).trans hc
  · rcases le_total 0 u with h|h
    · exact he.trans (mul_le_mul_of_nonneg_left ha h)
    · exact hf.trans (mul_le_mul_of_nonpos_left hb h)

theorem interval (hw : Window storeFit.center storedRadius w)
    (ht : t.support = true) :
    t.l * (t.x.length w * reference) ≤ (countScale:ℝ) * t.numer w ∧
    (countScale:ℝ) * t.numer w ≤ t.u * (t.x.length w * reference) := by
  obtain ⟨_,ha,hb⟩ := denominator_bounds hw ht
  obtain ⟨hc,hd⟩ := numerator (t:=t) hw
  have hp : 0 ≤ (countScale:ℝ) := by rw [scale_value]; positivity
  simp only [Mark.support,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨_,e⟩,f⟩,g⟩,h⟩ := ht
  refine corners ha hb ?_ ?_ ?_ ?_
  · exact le_trans (by exact_mod_cast e) (mul_le_mul_of_nonneg_left hc hp)
  · exact le_trans (by exact_mod_cast f) (mul_le_mul_of_nonneg_left hc hp)
  · exact le_trans (mul_le_mul_of_nonneg_left hd hp) (by exact_mod_cast g)
  · exact le_trans (mul_le_mul_of_nonneg_left hd hp) (by exact_mod_cast h)

def unit : ℝ := 1/(1200*10^15)

theorem projection_formula (t : Mark) (w : Fit) :
    correction (t.x.along w) t.change = t.numer w / t.x.length w / 1200 := by
  rw [correction, Mark.change, Point.along, Mark.numer]
  dsimp only
  ring

theorem measured (hw : Window storeFit.center storedRadius w) (ht : t.support = true) :
    t.l * unit * reference ≤ correction (t.x.along w) t.change ∧
      correction (t.x.along w) t.change ≤ t.u * unit * reference := by
  have hp := (denominator_bounds hw ht).1
  obtain ⟨hl,hu⟩ := interval hw ht
  rw [projection_formula]
  rw [scale_value] at hl hu
  unfold unit
  constructor
  · rw [le_div_iff₀ (by norm_num),le_div_iff₀ hp]
    linarith only [hl]
  · rw [div_le_iff₀ (by norm_num),div_le_iff₀ hp]
    linarith only [hu]

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.corners
#print axioms QuantumLearning.Receiver.Robust.Jacobi.interval
#print axioms QuantumLearning.Receiver.Robust.Jacobi.projection_formula
#print axioms QuantumLearning.Receiver.Robust.Jacobi.measured

