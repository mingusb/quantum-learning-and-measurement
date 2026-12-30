import KerrScattering
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Elapsed time from bounds on the local rate
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- Geometrized time in days at the mass fixed in the example. -/
def day : ℝ := 4300000 * 132712440041279419000 / 299792458^3 / 86400

theorem day_pos : 0 < day := by norm_num [day]

theorem sqrt_two : Real.sqrt 2 ∈ Icc 1.41421356 1.41421357 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

theorem elapsed {f g u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (u x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (v x) x)
    (h : ∀ x ∈ Icc a b, u x ≤ v x) :
    f b - f a ≤ g b - g a := by
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (fun t => g t - f t) (v x - u x) x :=
    (hg x hx).sub (hf x hx)
  have hm : MonotoneOn (fun t => g t - f t) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact sub_nonneg.mpr (h x (interior_subset hx))
  linarith only [show g a - f a ≤ g b - f b from hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.day_pos
#print axioms QuantumLearning.Tidal.Flow.Timing.sqrt_two
#print axioms QuantumLearning.Tidal.Flow.Timing.elapsed

