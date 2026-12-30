import DustIsolated
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The radiative tide of a projected harmonic orbit
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

/-- The four derivatives are ordinary derivatives, including at the observation time.
The last one is twice the complex tidal field. -/
structure Radiates (Q E : ℝ → ℂ) : Prop where
  differentiates : ∃ A B C : ℝ → ℂ, ∀ t : ℝ,
    HasDerivAt Q (A t) t ∧ HasDerivAt A (B t) t ∧ HasDerivAt B (C t) t ∧
    HasDerivAt C (2 * E t) t

def binary (z p : ℝ → ℂ) (ω k : ℝ) (t : ℝ) : ℂ :=
  4*k*(ω:ℂ)^2 *((ω:ℂ)^2*(z t)^2 - (p t)^2)

theorem quadrupole {z p : ℝ → ℂ} {ω : ℝ} (k : ℝ)
    (hz : ∀ t, HasDerivAt z (p t) t)
    (hp : ∀ t, HasDerivAt p (-((ω:ℂ)^2)*z t) t) :
    Radiates (fun t => (k:ℂ) * (z t * z t)) (binary z p ω k) := by
  refine ⟨⟨fun t => (2*k:ℂ)*(z t*p t),
    fun t => (2*k:ℂ)*(p t*p t - (ω:ℂ)^2*(z t*z t)),
    fun t => (-8*k*(ω:ℂ)^2)*(z t*p t),fun t => ?_⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · convert ((hz t).mul (hz t)).const_mul (k:ℂ) using 1
    ring
  · convert ((hz t).mul (hp t)).const_mul (2*k:ℂ) using 1
    ring
  · convert (((hp t).mul (hp t)).fun_sub
      (((hz t).mul (hz t)).const_mul ((ω:ℂ)^2))).const_mul (2*k:ℂ) using 1
    ring
  · convert ((hz t).mul (hp t)).const_mul (-8*k*(ω:ℂ)^2) using 1
    unfold binary
    ring

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.quadrupole

