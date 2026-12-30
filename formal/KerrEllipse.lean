import KerrAutonomous

/-!
# Latitude speed as the norm of a point on an ellipse, including degenerate axes
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000


def point (a b u : ℝ) : ℂ := ⟨a*Real.cos u,b*Real.sin u⟩
def pace (a b u : ℝ) := ‖point a b u‖

theorem pace_bound (a b u : ℝ) : pace a b u ≤ |a| + |b| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [point,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one u))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one u))

theorem pace_lip (a b u v : ℝ) : |pace a b u - pace a b v| ≤ (|a| + |b|) * |u-v| := by
  apply (abs_norm_sub_norm_le _ _).trans
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [point, Complex.sub_re, Complex.sub_im,← mul_sub, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le u v) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u v) (abs_nonneg _))

theorem pace_square (a b u : ℝ) :
    pace a b u ^ 2 = a^2 * Real.cos u ^ 2 + b^2 * Real.sin u ^ 2 := by
  rw [pace,Complex.sq_norm,point,Complex.normSq_mk]
  ring

theorem phase_solution (a b u : ℝ) {T : ℝ} (ht : 0 < T) :
    ∃ f : ℝ → ℝ, f 0 = u ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt f (pace a b (f t)) t := by
  refine bounded_ode (by positivity : 0 ≤ |a| + |b|) (pace_lip a b) ?_ u ht
  intro v
  rw [abs_of_nonneg (show 0 ≤ pace a b v from norm_nonneg _)]
  exact pace_bound a b v

end QuantumLearning.Tidal.Flow.Infall

#print axioms QuantumLearning.Tidal.Flow.Infall.pace_bound
#print axioms QuantumLearning.Tidal.Flow.Infall.pace_lip
#print axioms QuantumLearning.Tidal.Flow.Infall.pace_square
#print axioms QuantumLearning.Tidal.Flow.Infall.phase_solution

