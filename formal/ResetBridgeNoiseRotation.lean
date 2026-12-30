import ResetBridgeNoiseGamma

/-!
# A fixed real rotation matches both possible output vectors
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


def transform (b c s : ℝ) := rotate (2*ground b*excited b*c) s
def phasor (x y : ℝ) : ℂ := (x:ℂ)+Complex.I*y
def passed (v t : ℝ) (x : Q → ℂ) := gate (phasor v t) *ᵥ x

theorem rotation (hb : b ∈ Set.Icc (0:ℝ) 1) (h : v^2+t^2=1)
    (hs : v*s=b*c) (hc : c^2+(s*t)^2=1) :
    (2*ground b*excited b*c)^2 + s^2 = 1 := by
  rw [mul_pow,mul_pow,mul_pow,ground_sq hb,excited_sq hb]
  linear_combination hc - s^2 * h + congrArg (· ^ 2) hs

theorem fixed (hb : b ∈ Set.Icc (0:ℝ) 1) (h : v^2+t^2=1)
    (hs : v*s=b*c) (hc : c^2+(s*t)^2=1) :
    (transform b c s)ᴴ * transform b c s = 1 :=
  rotate_unitary (rotation hb h hs hc)

theorem matching (hb : b ∈ Set.Icc (0:ℝ) 1) (h : v^2+t^2=1) (hs : v*s=b*c) :
    transform b c s *ᵥ passed v t (right b) =
      phasor c (s*t) • passed v t (left b) := by
  have ha := ground_sq hb
  have he := excited_sq hb
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [transform,passed,gate,phasor,mulVec,dotProduct,Fin.sum_univ_two,left,right,rotate]
  · linear_combination 2*ground b*c * he + ground b * hs
  · ring
  · linear_combination 2*excited b*v*c * ha - excited b*v * hs + excited b*s * h
  · linear_combination 2*excited b*t*c * ha - excited b*t * hs

end Encoder
end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.fixed
#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.matching
