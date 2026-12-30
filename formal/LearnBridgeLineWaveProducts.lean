import LearnBridgeLineQuadrature

/-!
# Two independent quadratures produce the active-label ordered kernel
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
variable {p j n m : ℕ}

def cosine (z : Line) (a t : ℝ) := a * √z.2 * Real.cos (freq z.1 * t)
def sine (z : Line) (a t : ℝ) := a * √z.2 * Real.sin (freq z.1 * t)

theorem cosine_bound (z : Line) (a : ℝ) :
    Envelope (cosine z a) (|a| * √z.2) := by
  refine ⟨(show Continuous (cosine z a) by unfold cosine; fun_prop).stronglyMeasurable,?_⟩
  intro t
  rw [cosine,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

theorem sine_bound (z : Line) (a : ℝ) :
    Envelope (sine z a) (|a| * √z.2) := by
  refine ⟨(show Continuous (sine z a) by unfold sine; fun_prop).stronglyMeasurable,?_⟩
  intro t
  rw [sine,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

theorem mix_wave (z : Line) (a t : ℝ) (x : Seed) :
    mix (cosine z a) (sine z a) x t = a * sample z x t := by
  rw [mix,cosine,sine,sample,waveAt_eq,freq]
  ring

theorem wave_product {z : Line} (h : 0 ≤ z.2) (a t u : ℝ) :
    cosine z a t * cosine z a u + sine z a t * sine z a u =
      a*a * (z.2 * Real.cos (freq z.1 * (t-u))) := by
  simp only [cosine,sine,mul_sub,Real.cos_sub]
  calc
    _ = a*a * ((√z.2)^2 * (Real.cos (freq z.1*t) * Real.cos (freq z.1*u) +
      Real.sin (freq z.1*t) * Real.sin (freq z.1*u))) := by ring
    _ = _ := by rw [Real.sq_sqrt h]

variable [Fintype ι] {M : ℝ} {z : Line}

theorem active_kernel (i : ι) (h : admissible M s z) (b b' : Bool) (p : Domain) :
    pair (spike i h) (b,i) (b',i) p = ((z.2 * Real.cos (freq z.1*(p.1-p.2)) : ℝ) : ℂ) := by
  rw [pair]
  split
  · exact paired_kernel i h _
  rw [paired_kernel,← neg_sub p.1 p.2,mul_neg,Real.cos_neg]

theorem absent (i : ι) (h : admissible M s z) (j k : ι)
    (ha : j ≠ i ∨ k ≠ i) (b b' : Bool) (p : Domain) :
    pair (spike i h) (b,j) (b',k) p = 0 := by
  classical
  rw [pair]
  split <;> rw [covariance] <;> rcases ha with ha | ha <;> simp [ha]

#print axioms wave_product
#print axioms active_kernel
#print axioms absent

end Expansion
end Lines
end QuantumLearning.Stationary
