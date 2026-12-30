import KerrReciprocalRoot

/-!
# Separating the potential correction from the binding energy
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

theorem amp_nonneg (y : ℝ) : 0 ≤ amp y := Real.sqrt_nonneg _

theorem split_amp {z h : ℝ} (hz : z ∈ Icc 0 0.005) (hh : h ∈ Icc 0 0.18) :
    approxRoot 0.25 z - 0.51*h ≤ amp (z-h) ∧
    amp (z-h) ≤ approxRoot 0.4 z - 0.428*h ∧ amp (z-h) ≤ 2 := by
  obtain ⟨hl,hu⟩ := infall_root (y:=z-h) (by linarith only [hz.1,hh.2])
    (by linarith only [hz.2,hh.1])
  unfold approxRoot at *
  have ha := mul_le_mul_of_nonneg_right hz.2 hh.1
  have hb := mul_nonneg hz.1 hh.1
  have hc := mul_le_mul_of_nonneg_right hh.2 hh.1
  have hd := pow_le_pow_left₀ hz.1 hz.2 2
  refine ⟨?_,?_,?_⟩
  · linarith only [hl,ha,sq_nonneg h,hh.1]
  · linarith only [hu,hb,hc]
  · linarith only [hu,hb,hc,hh.1,hz.2,hd]

theorem tail_ratio {r g : ℝ} (hr : r ∈ Icc 1.7 3800) (hg : g ∈ Icc 0.45 0.491) :
    g / r^2 ∈ Icc 0 0.18 := by
  have ha := pow_le_pow_left₀ (by norm_num) hr.1 2
  have hp : 0 < r^2 := by linarith only [ha]
  refine ⟨div_nonneg (by linarith only [hg.1]) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [hg.2,ha]

theorem amplified {r z g d : ℝ} (hr : r ∈ Icc 1.7 3800) (hz : z ∈ Icc 0 0.005)
    (hg : g ∈ Icc 0.45 0.491) (hd : d ∈ Icc 0 0.00003) :
    approxRoot 0.25 z - 0.26/r^2 ≤ (1+d/r^2)*amp (z-g/r^2) ∧
    (1+d/r^2)*amp (z-g/r^2) ≤ approxRoot 0.4 z - 0.18/r^2 := by
  have hp : 0 < r := by linarith only [hr.1]
  have h₀ := div_nonneg hd.1 (sq_nonneg r)
  obtain ⟨hl,hu,hb⟩ := split_amp hz (tail_ratio hr hg)
  have hl' : 0.51*(g/r^2) ≤ 0.26/r^2 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hg.2]) (sq_nonneg _)
  have hu' : d/r^2*2 + 0.18/r^2 ≤ 0.428*(g/r^2) := by
    rw [div_mul_eq_mul_div,← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hg.1,hd.2]) (sq_nonneg _)
  constructor
  · linarith only [hl,hl',mul_nonneg h₀ (amp_nonneg (z-g/r^2))]
  · linarith only [hu,hu',mul_le_mul_of_nonneg_left hb h₀]

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.amp_nonneg
#print axioms QuantumLearning.Tidal.Flow.Timing.split_amp
#print axioms QuantumLearning.Tidal.Flow.Timing.tail_ratio
#print axioms QuantumLearning.Tidal.Flow.Timing.amplified

