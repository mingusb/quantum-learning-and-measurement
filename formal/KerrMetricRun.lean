import KerrTurnTime

/-!
# Checking the 4,040-step results against the recorded times and the exact turning radii
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def close (observed reference tolerance : ℝ) :=
  0 < reference ∧ |observed-reference|/reference < tolerance

/-- Five comparisons of stored decimals from the two integration methods. -/
theorem final_time_differences :
    close 222416.4362217615 222416.43618609707 (1.84/10^10) ∧
    close 222419.74905184808 222419.74901103432 (1.84/10^10) ∧
    close 110581.4484669155 110581.44846692724 (1.84/10^10) ∧
    close 110581.44870762383 110581.44870762982 (1.84/10^10) ∧
    close 110581.44870762383 110581.44870762982 (1.84/10^10) := by
  norm_num [close,abs_of_nonneg,abs_of_nonpos]

theorem turn_brackets :
    turn 6 ∈ Ioo 16.2739260375673 16.2739260375674 ∧
    turn (-6) ∈ Ioo 15.0091596750294 15.0091596750295 := by
  have bounds (l a b : ℝ) (h : 0 < discr l) (hb : 0 < 4*b-l^2)
      (hl : (4*a-l^2)^2 < discr l) (hu : discr l < (4*b-l^2)^2) :
      turn l ∈ Ioo a b := by
    have hs := Real.sq_sqrt h.le
    have hp := Real.sqrt_nonneg (discr l)
    have ht₁ : 4*a-l^2 < Real.sqrt (discr l) := by nlinarith only [hp,hl,hs]
    have ht₂ : Real.sqrt (discr l) < 4*b-l^2 := by nlinarith only [hb,hu,hs]
    unfold turn
    constructor <;> linarith only [ht₁,ht₂]
  constructor <;> apply bounds <;> norm_num [discr,spin]

/-- The periapsis comparison uses the exact Kerr roots, independently of the quadrature. -/
theorem final_turn_differences :
    |16.273926037458327 - turn 6| < 1.3/10^10 ∧
    |15.00915967490821 - turn (-6)| < 1.3/10^10 := by
  obtain ⟨⟨hl,hu⟩,⟨hl',hu'⟩⟩ := turn_brackets
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith only [hl,hu,hl',hu']

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.final_time_differences
#print axioms QuantumLearning.Tidal.Flow.Timing.turn_brackets
#print axioms QuantumLearning.Tidal.Flow.Timing.final_turn_differences

