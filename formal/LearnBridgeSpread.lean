import LearnBridgeLabPrice

/-!
# A spreading probability spectrum and a moving atom
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary
namespace Examples
open Calibration Spectrum Lab
variable {n : ℕ} {G r w : ℝ}

def scalar (ν : Measure ℝ) [IsProbabilityMeasure ν] : Spectrum Unit 1 where
  ν := ν
  finite := inferInstance
  mass := (probReal_univ (μ := ν)).le
  vector _ _ := Lines.axis ()
  strong _ := stronglyMeasurable_const
  normalized := Eventually.of_forall fun _ => by simp [Lines.axis_unit]

def point (n : ℕ) := scalar (Measure.dirac (n+1 : ℝ))

def packet (n : ℕ) := Set.Icc (n+1 : ℝ) (2*(n+1))

def uniform (n : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (n+1 : ℝ))⁻¹ • volume.restrict (packet n)

instance probability (n : ℕ) : IsProbabilityMeasure (uniform n) where
  measure_univ := by
    rw [uniform,smul_apply,Measure.restrict_apply_univ,packet,Real.volume_Icc,smul_eq_mul,
      show (2*((n:ℝ)+1)-(n+1)) = n+1 by ring]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

def spread (n : ℕ) := scalar (uniform n)

theorem spread_mass (n : ℕ) : (spread n).ν.real Set.univ = 1 :=
  probReal_univ (μ := uniform n)

theorem spread_apply (n : ℕ) (s : Set ℝ) :
    (spread n).ν.real s = volume.real (s ∩ packet n) / (n+1) := by
  change (uniform n).real s = _
  rw [Measure.real,uniform,smul_apply,packet,Measure.restrict_apply' measurableSet_Icc,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
    div_eq_mul_inv,mul_comm]
  rfl

theorem spread_band (n : ℕ) (w : ℝ) (hr : 0 < r) :
    (spread n).ν.real (Set.Icc (w-r) (w+r)) ≤ 2*r/(n+1) := by
  rw [spread_apply]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (measureReal_mono Set.inter_subset_left (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  linarith

#print axioms spread_mass
#print axioms spread_band

end Examples
end QuantumLearning.Stationary
