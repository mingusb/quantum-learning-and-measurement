import ReceiverCenter
import GuardedPhaseLaw

/-!
# Balanced axes and strengths for a protected memory
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

abbrev Step := Fin 200

def costRatio : ℝ := 199 / 9801
def exposureLoss (_ : Step) : ℝ := 99/100

theorem exposureLoss_valid (i : Step) : Valid (exposureLoss i) := by
  norm_num [Valid, exposureLoss]

theorem exposureLoss_eq (i : Step) : lossRatios exposureLoss i = costRatio := by
  norm_num [lossRatios, noise, exposureLoss, costRatio]

def size : ℝ := Real.sqrt (costRatio * spread)
def radius (i : Step) : ℝ := Real.sqrt (exposures i).energy
def strength (i : Step) : ℝ := radius i / size

theorem costRatio_pos : 0 < costRatio := by norm_num [costRatio]

theorem size_pos : 0 < size :=
  Real.sqrt_pos.2 (mul_pos costRatio_pos (Nat.cast_pos.mpr spread_pos))

theorem size_sq : size^2 = costRatio * spread :=
  Real.sq_sqrt (mul_nonneg costRatio_pos.le (Nat.cast_nonneg _))

theorem radius_pos (i : Step) : 0 < radius i :=
  Real.sqrt_pos.2 (Int.cast_pos.mpr (exposure_small i).1)

theorem radius_sq (i : Step) : radius i ^ 2 = (exposures i).energy :=
  Real.sq_sqrt (Int.cast_pos.mpr (exposure_small i).1 |>.le)

theorem strength_valid : strength ∈ cube Step := by
  intro i
  refine ⟨div_nonneg (radius_pos i).le size_pos.le, (div_le_one size_pos).2 ?_⟩
  apply le_of_sq_le_sq _ size_pos.le
  rw [radius_sq, size_sq, costRatio]
  have h : (9801 : ℝ) * (exposures i).energy ≤ 199 * spread := by
    exact_mod_cast (exposure_small i).2
  linarith

theorem transverse (i : Step) :
    ((exposures i).rx : ℝ)^2 + ((exposures i).ry : ℝ)^2 = radius i ^ 2 := by
  rw [radius_sq, Panel.energy]
  push_cast
  rfl

def matched (i : Step) : Axis where
  x := (exposures i).rx / radius i
  y := (exposures i).ry / radius i
  valid := by
    rw [div_pow, div_pow, ← add_div, transverse, div_self (pow_ne_zero 2 (radius_pos i).ne')]

def fixedAxes (i : Step) : Orientation := ⟨matched i, matched i, matched i⟩

def speeds (d : Direction) (i : Step) : ℝ := (fixedAxes i).rate (exposures i) d

theorem matched_gain (d : Direction) (i : Step) :
    speeds d i * strength i =
      ((exposures i).weight * d.signal + 6 * (exposures i).rx * d.plus +
        6 * (exposures i).ry * d.cross) / size := by
  simp only [speeds, fixedAxes, Orientation.rate, Axis.rate, matched, strength,
    Panel.weight, Panel.x, Panel.y]
  push_cast
  have hr := (radius_pos i).ne'
  have hs := size_pos.ne'
  field_simp
  ring

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.exposureLoss_valid
#print axioms QuantumLearning.Receiver.exposureLoss_eq
#print axioms QuantumLearning.Receiver.size_pos
#print axioms QuantumLearning.Receiver.size_sq
#print axioms QuantumLearning.Receiver.radius_pos
#print axioms QuantumLearning.Receiver.radius_sq
#print axioms QuantumLearning.Receiver.strength_valid
#print axioms QuantumLearning.Receiver.transverse
#print axioms QuantumLearning.Receiver.matched_gain

