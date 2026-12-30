import KerrDuration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A regular latitude quadrature including the equatorial orbit
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

def band : Set ℝ := Ioo (-2) 2
def inclination (u : Momentum) := start*u.z
def flatten (u : Momentum) := spin^2*(1-u.e^2)
def latitudeSq (u : Momentum) (y : ℝ) :=
  1 - flatten u*(Real.sin (inclination u*y)/inclination u)^2
def polarRate (u : Momentum) (y : ℝ) := 1 / Real.sqrt (latitudeSq u y)

theorem band_domain : Domain band :=
  ⟨isOpen_Ioo,convex_Ioo _ _,by norm_num [band]⟩

variable {u : Momentum} {y : ℝ}

theorem inclination_lt (p : Drop u) : |inclination u| < 1 := by
  have he : inclination u ^ 2 < 1 := p.tilt
  rw [abs_lt]
  constructor <;> nlinarith

theorem flatten_bound (p : Drop u) : flatten u ∈ Ioo 0 0.000002 := by
  unfold flatten spin
  constructor <;> linarith only [p.energy.1,p.energy.2]

theorem bounded_sine_ratio (s y : ℝ) : |Real.sin (s*y)/s| ≤ |y| := by
  by_cases hs : s = 0
  · simp [hs]
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hs),mul_comm,← abs_mul]
  exact Real.abs_sin_le_abs

theorem latitude_bounds (p : Drop u) (hy : y ∈ band) :
    0 < latitudeSq u y ∧ latitudeSq u y ≤ 1 := by
  have h₁ := (bounded_sine_ratio (inclination u) y).trans_lt (abs_lt.mpr hy)
  have h₂ := pow_lt_pow_left₀ h₁ (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs] at h₂
  have hb := flatten_bound p
  have hi := mul_lt_mul_of_pos_left h₂ hb.1
  have hl := mul_nonneg hb.1.le (sq_nonneg (Real.sin (inclination u*y)/inclination u))
  unfold latitudeSq
  constructor <;> linarith only [hi,hb.2,hl]

theorem polar_reg (p : Drop u) : Regular band (polarRate u) := by
  have h : Continuous (latitudeSq u) := by
    unfold latitudeSq
    fun_prop
  refine ⟨band_domain,continuousOn_const.div h.sqrt.continuousOn ?_,?_⟩
  · exact fun _ hy => (Real.sqrt_pos.mpr (latitude_bounds p hy).1).ne'
  · exact fun _ hy => one_div_pos.mpr (Real.sqrt_pos.mpr (latitude_bounds p hy).1)

theorem polar_slow (p : Drop u) (hy : y ∈ band) : 1 ≤ polarRate u y := by
  have ⟨hl,hu⟩ := latitude_bounds p hy
  unfold polarRate
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hl),one_mul,Real.sqrt_le_iff]
  exact ⟨zero_le_one,by simpa using hu⟩

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.band_domain
#print axioms QuantumLearning.Tidal.Flow.inclination_lt
#print axioms QuantumLearning.Tidal.Flow.flatten_bound
#print axioms QuantumLearning.Tidal.Flow.bounded_sine_ratio
#print axioms QuantumLearning.Tidal.Flow.latitude_bounds
#print axioms QuantumLearning.Tidal.Flow.polar_reg
#print axioms QuantumLearning.Tidal.Flow.polar_slow

