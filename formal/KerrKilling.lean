import KerrCoordinates

/-!
# The constants of motion in ingoing coordinates
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

/-- The two linear forms in the ingoing Kerr metric, applied to the tangent. -/
def omega1 (u : Momentum) (x : ℝ) :=
  advanceRate u x / sigma u x - spin*belt u x*(azimuthRate u x / sigma u x)
def omega2 (u : Momentum) (x : ℝ) :=
  area (radius x)*(azimuthRate u x / sigma u x) - spin*(advanceRate u x / sigma u x)
def inwardRate (u : Momentum) (x : ℝ) := -Real.sqrt (factor u x)/sigma u x
def energyCov (u : Momentum) (x : ℝ) :=
  -del (radius x)/sigma u x*omega1 u x + inwardRate u x -
  spin*belt u x/sigma u x*omega2 u x
def axialCov (u : Momentum) (x : ℝ) :=
  -spin*belt u x*(-del (radius x)/sigma u x*omega1 u x + inwardRate u x) +
    area (radius x)*belt u x/sigma u x*omega2 u x

variable {u : Momentum} {x : ℝ}

theorem forms (u : Momentum) (h : x ∈ chart) :
    omega1 u x = ratio u x ∧ omega2 u x = -spin*u.e := by
  have hs := (sigma_bound u h).1
  have he := belt_swap u x
  unfold omega1 omega2 advanceRate azimuthRate
  constructor
  · field_simp
    linear_combination 100*ratio u x * he
  · field_simp
    linear_combination -100*u.e * he

theorem killing (p : Drop u) (h : x ∈ chart) :
    energyCov u x = -u.e ∧ axialCov u x = u.l ∧ 0 < omega1 u x := by
  have hs := (sigma_bound u h).1
  have hr := rationalized p h
  unfold pol at hr
  obtain ⟨f,g⟩ := forms u h
  refine ⟨?_,?_,f.symm ▸ ratio_pos p h⟩
  · unfold energyCov inwardRate
    rw [f,g]
    field_simp
    linear_combination -100*hr - 100*u.e * belt_swap u x
  · unfold axialCov inwardRate
    rw [f,g,p.axial]
    field_simp
    linear_combination 7*belt u x * hr

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.forms
#print axioms QuantumLearning.Tidal.Flow.killing

