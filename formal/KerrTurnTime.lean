import KerrTurnPrimitive

/-!
# Integrating the two bounds through the turning point
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def span (s b a d k j : ℝ) :=
  s * (2*a*(3800/3 + b/6 + 9) + k*d^2*j)

def bound (l k : ℝ) :=
  span (Real.sqrt 2) (turn l) (extent l) (inner l) k (2*arc (turn l) (extent l))

variable {l : ℝ}

theorem extent_sq (h : incoming l) : extent l ^ 2 = 3800 - turn l :=
  Real.sq_sqrt (sub_nonneg.mpr (roots_order h).2.2.2.le)

theorem span_formula (h : incoming l) (k : ℝ) :
    antideriv l k (extent l) - antideriv l k (-extent l) = bound l k := by
  have ha : arc (turn l) (-extent l) = -arc (turn l) (extent l) := by
    unfold arc
    rw [neg_div,Real.arctan_neg,neg_div]
  unfold bound span antideriv
  rw [ha]
  linear_combination Real.sqrt 2 * extent l * roots_sum h +
    2/3 * Real.sqrt 2 * extent l * extent_sq h

theorem return_bounds (h : incoming l) :
    bound l (3/8) ≤ clock l (extent l) ∧ clock l (extent l) ≤ bound l (1/2) := by
  have he : -extent l ≤ extent l := neg_le_self (Real.sqrt_nonneg _)
  have ha (k : ℝ) (x : ℝ) (_ : x ∈ Icc (-extent l) (extent l)) := antideriv_rate h k x
  have hc (x : ℝ) (_ : x ∈ Icc (-extent l) (extent l)) := clock_rate h x
  have hl := elapsed he (ha (3/8)) hc (fun x _ => (swing_bounds h x).1)
  have hu := elapsed he hc (ha (1/2)) (fun x _ => (swing_bounds h x).2)
  have hs : clock l (-extent l) = 0 := by simp [clock]
  rw [hs,sub_zero,span_formula h] at hl hu
  exact ⟨hl,hu⟩

theorem span_mono {s b a d k j S B A D J : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hk : 0 ≤ k) (hj : 0 ≤ j)
    (hs' : s ≤ S) (hb' : b ≤ B) (ha' : a ≤ A) (hd' : d ≤ D) (hj' : j ≤ J) :
    span s b a d k j ≤ span S B A D k J := by
  have hS := hs.trans hs'
  have hB := hb.trans hb'
  have hD := hd.trans hd'
  have hA := ha.trans ha'
  have hJ := hj.trans hj'
  unfold span
  gcongr

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.extent_sq
#print axioms QuantumLearning.Tidal.Flow.Timing.span_formula
#print axioms QuantumLearning.Tidal.Flow.Timing.return_bounds
#print axioms QuantumLearning.Tidal.Flow.Timing.span_mono

