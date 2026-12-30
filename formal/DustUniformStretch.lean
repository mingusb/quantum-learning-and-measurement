import DustUniformTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The two independent solutions for a tide constant on the interval
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

theorem eigen {z : ℂ} {f g : ℝ → ℝ} {c : ℝ}
    (hz : ∀ t ∈ Icc 0 p.T, pull (p.E t) z = c • z)
    (hf : ∀ t : ℝ, HasDerivAt f (g t) t) (hg : ∀ t : ℝ, HasDerivAt g (f t*c) t)
    (hx : f 0 = 1) (hv : g 0 = 0) :
    p.endpoint z = f p.T • z := by
  have h : Trajectory vacuum p.E p.T (fun t => f t • z) (fun t => g t • z) := by
    refine ⟨fun t _ => (hf t).smul_const z,fun t ht => ?_⟩
    have he : pull (p.E t) (f t • z) = f t • pull (p.E t) z := by
      simp only [pull,Complex.real_smul,map_mul,Complex.conj_ofReal]
      ring
    simp only [vacuum,zero_add,he,hz t ht,smul_smul]
    exact (hg t).smul_const z
  exact (p.agrees h (by simp [hx]) (by simp [hv]) p.last_time).symm

theorem growing {z : ℂ} {k : ℝ}
    (hz : ∀ t ∈ Icc 0 p.T, pull (p.E t) z = (k^2) • z) :
    p.endpoint z = Real.cosh (k*p.T) • z := by
  refine p.eigen (f := fun t => Real.cosh (k*t)) (g := fun t => Real.sinh (k*t)*k)
    hz ?_ ?_ (by simp) (by simp)
  · intro t
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul k).cosh
  · intro t
    convert (((hasDerivAt_id' t).const_mul k).sinh.mul_const k) using 1
    ring

theorem shrinking {z : ℂ} {k : ℝ}
    (hz : ∀ t ∈ Icc 0 p.T, pull (p.E t) z = (-(k^2)) • z) :
    p.endpoint z = Real.cos (k*p.T) • z := by
  refine p.eigen (f := fun t => Real.cos (k*t)) (g := fun t => -Real.sin (k*t)*k)
    hz ?_ ?_ (by simp) (by simp)
  · intro t
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul k).cos
  · intro t
    convert (((hasDerivAt_id' t).const_mul k).sin.neg.mul_const k) using 1
    ring

end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.eigen
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.growing
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.shrinking

