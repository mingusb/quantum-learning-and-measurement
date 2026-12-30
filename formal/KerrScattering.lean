import KerrBarrier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Removing the turning singularity with a signed square-root parameter
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

def swing (l x : ℝ) := turn l + x^2
def weight (l x : ℝ) :=
  Real.sqrt (2*(swing l x)^3/(swing l x-inner l))
def extent (l : ℝ) := Real.sqrt (start-turn l)
def clock (l x : ℝ) := ∫ y in -extent l..x, weight l y

variable {l : ℝ}

theorem swing_pos (h : incoming l) (x : ℝ) :
    0 < swing l x ∧ 0 < swing l x - inner l := by
  obtain ⟨hi,_,ht,_⟩ := roots_order h
  unfold swing
  constructor <;> nlinarith [sq_nonneg x]

theorem weight_pos (h : incoming l) (x : ℝ) : 0 < weight l x := by
  obtain ⟨p,q⟩ := swing_pos h x
  unfold weight
  positivity

theorem weight_cont (h : incoming l) : Continuous (weight l) := by
  have hc : Continuous (swing l) := continuous_const.add (continuous_id'.pow 2)
  exact (((continuous_const.mul (hc.pow 3)).div (hc.sub continuous_const)
    (fun x => (swing_pos h x).2.ne')).sqrt)

theorem clock_rate (h : incoming l) (x : ℝ) :
    HasDerivAt (clock l) (weight l x) x := by
  have hc := weight_cont h
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem increasing_clock (h : incoming l) : StrictMono (clock l) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(clock_rate h x).deriv]
  exact weight_pos h x

theorem swing_rate (l x : ℝ) : HasDerivAt (swing l) (2*x) x := by
  simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by rfl,pow_one,mul_one] using! (((hasDerivAt_id' x).pow 2).const_add (turn l))

theorem swing_equation (h : incoming l) (x : ℝ) :
    (swing l x ^ 2)^2 * (2*x / weight l x)^2 = radial spin 1 l 0 (swing l x) := by
  obtain ⟨p,q⟩ := swing_pos h x
  rw [div_pow,root_factor h,show swing l x - turn l = x^2 by unfold swing; ring]
  unfold weight
  rw [Real.sq_sqrt (by positivity)]
  field_simp

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.swing_pos
#print axioms QuantumLearning.Tidal.Flow.weight_pos
#print axioms QuantumLearning.Tidal.Flow.weight_cont
#print axioms QuantumLearning.Tidal.Flow.clock_rate
#print axioms QuantumLearning.Tidal.Flow.increasing_clock
#print axioms QuantumLearning.Tidal.Flow.swing_rate
#print axioms QuantumLearning.Tidal.Flow.swing_equation

