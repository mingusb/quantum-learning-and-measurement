import KerrPolar
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Latitude and angular velocity in the radial chart
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

def latPhase (u : Momentum) (x : ℝ) := solve band (polarRate u) (mino u x)
def latitude (u : Momentum) (x : ℝ) := inclination u*latPhase u x
def angular (u : Momentum) (x : ℝ) :=
  inclination u * Real.sqrt (latitudeSq u (latPhase u x))

variable {u : Momentum} {x : ℝ}

theorem phase_bounds (p : Drop u) (h : x ∈ chart) :
    latPhase u x ∈ band ∧ |latPhase u x| < 1.5 ∧
    HasDerivAt (latPhase u) (Real.sqrt (latitudeSq u (latPhase u x))*minoRate u x) x := by
  have h₁ := mino_duration p h
  have h₂ : mino u x ∈ band := abs_lt.mp (h₁.trans (by norm_num : (1.5:ℝ) < 2))
  obtain ⟨a,_,b,c⟩ := short_inverse (polar_reg p) (fun _ hy => polar_slow p hy) h₂
  simp only [polarRate,one_div,inv_inv] at c
  exact ⟨a,b.trans_lt h₁,c.comp x (mino_rate p h)⟩

theorem latitude_rate (p : Drop u) (h : x ∈ chart) :
    HasDerivAt (latitude u) (angular u x * minoRate u x) x := by
  unfold angular
  rw [mul_assoc]
  exact (phase_bounds p h).2.2.const_mul _

theorem avoids_axis (p : Drop u) (h : x ∈ chart) :
    |latitude u x| < 1.5 ∧ 0 < Real.cos (latitude u x) := by
  have hb := (phase_bounds p h).2.1
  have hl : |latitude u x| < 1.5 := by
    unfold latitude
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inclination_lt p).le).trans_lt hb
  exact ⟨hl,Real.cos_pos_of_mem_Ioo (abs_lt.mp (hl.trans (by linarith [Real.pi_gt_three])))⟩

theorem angular_identity (p : Drop u) (h : x ∈ chart) :
    angular u x ^ 2 = carter u - flatten u * (Real.sin (latitude u x))^2 := by
  have hp := (latitude_bounds p (phase_bounds p h).1).1
  unfold angular
  rw [mul_pow,Real.sq_sqrt hp.le]
  change inclination u^2 * latitudeSq u (latPhase u x) =
    inclination u^2 - flatten u * (Real.sin (latitude u x))^2
  unfold latitudeSq latitude
  by_cases hs : inclination u = 0
  · simp [hs]
  field_simp

theorem equator_start (p : Drop u) :
    latitude u 0 = 0 ∧ angular u 0 = inclination u := by
  have h₀ : latPhase u 0 = 0 := by
    unfold latPhase mino
    rw [prim_zero,solve_zero (polar_reg p)]
  simp [latitude,angular,h₀,latitudeSq]

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.phase_bounds
#print axioms QuantumLearning.Tidal.Flow.latitude_rate
#print axioms QuantumLearning.Tidal.Flow.avoids_axis
#print axioms QuantumLearning.Tidal.Flow.angular_identity
#print axioms QuantumLearning.Tidal.Flow.equator_start

