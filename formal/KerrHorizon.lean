import KerrInitial

/-!
# Rationalizing the ingoing radial term without division by the horizon function
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

/-- Regular ingoing coordinates v and φ̃. The quantity ratio is formed
without dividing by Δ, including on the future horizon. -/
def del (r : ℝ) := r^2 - 2*r + spin^2
def area (r : ℝ) := r^2 + spin^2
def pol (u : Momentum) (x : ℝ) := u.e * area (radius x)
def term (u : Momentum) (x : ℝ) := radius x^2 + (spin*u.e)^2 + carter u
def ratio (u : Momentum) (x : ℝ) :=
  term u x / (pol u x + Real.sqrt (factor u x))

variable {u : Momentum} {x : ℝ}

theorem pol_pos (p : Drop u) (hx : x ∈ chart) : 0 < pol u x := by
  have hp := radius_pos hx
  exact mul_pos p.positive (by unfold area; positivity)

theorem term_pos (u : Momentum) (hx : x ∈ chart) : 0 < term u x := by
  have hp := radius_pos hx
  unfold term carter
  positivity

theorem ratio_pos (p : Drop u) (hx : x ∈ chart) : 0 < ratio u x :=
  div_pos (term_pos u hx) (add_pos_of_pos_of_nonneg (pol_pos p hx) (Real.sqrt_nonneg _))

theorem ratio_cont (p : Drop u) : ContinuousOn (ratio u) chart := by
  have ht : Continuous (term u) := by unfold term radius; fun_prop
  have hp : Continuous (pol u) := by unfold pol area radius; fun_prop
  exact ht.continuousOn.div (hp.add (factor_cont u).sqrt).continuousOn
    (fun _ hx => (add_pos_of_pos_of_nonneg (pol_pos p hx) (Real.sqrt_nonneg _)).ne')

theorem separated_form (p : Drop u) (x : ℝ) :
    pol u x ^ 2 - del (radius x)*term u x = factor u x := by
  unfold factor radial pol area del term
  rw [p.axial]
  ring

theorem rationalized (p : Drop u) (hx : x ∈ chart) :
    del (radius x)*ratio u x = pol u x - Real.sqrt (factor u x) := by
  have hp := pol_pos p hx
  have hf := factor_pos p hx
  unfold ratio
  rw [← mul_div_assoc,div_eq_iff (by positivity)]
  linear_combination -separated_form p x + Real.sq_sqrt hf.le

theorem regular_product (p : Drop u) (hx : x ∈ chart) :
    ratio u x * (pol u x + Real.sqrt (factor u x)) = term u x := by
  have hp := pol_pos p hx
  have hf := factor_pos p hx
  exact div_mul_cancel₀ _ (by positivity)

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.pol_pos
#print axioms QuantumLearning.Tidal.Flow.term_pos
#print axioms QuantumLearning.Tidal.Flow.ratio_pos
#print axioms QuantumLearning.Tidal.Flow.ratio_cont
#print axioms QuantumLearning.Tidal.Flow.separated_form
#print axioms QuantumLearning.Tidal.Flow.rationalized
#print axioms QuantumLearning.Tidal.Flow.regular_product

