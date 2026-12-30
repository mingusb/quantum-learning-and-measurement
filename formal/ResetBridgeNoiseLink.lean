import ResetBridgeNoiseGram

/-!
# Relating the unscaled qubit circuit to a physical process tester
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


def block (b c s : ℝ) :=
  arms (ground b/√2) (excited b/√2) (2*ground b*excited b*c) s

theorem block_cross (hb : b ∈ Set.Icc (0:ℝ) 1) (h : v^2+t^2=1)
    (hs : v*s=b*c) (hc : c^2+(s*t)^2=1) :
    cross channelSpace (block b c s) := by
  refine arms_cross ?_ (rotation hb h hs hc)
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),ground_sq hb,excited_sq hb]
  ring

theorem qubit_overlap (h : v^2+t^2=1) (b c s : ℝ) :
    star (passed v t (left b)) ⬝ᵥ (transform b c s *ᵥ passed v t (right b)) =
      phasor (4*(ground b*excited b)^2*c + v*s*(ground b^2-excited b^2))
        (t*s*(ground b^2+excited b^2)) := by
  apply Complex.ext <;>
    simp [passed,transform,rotate,left,right,gate,phasor,mulVec,dotProduct,Fin.sum_univ_two,sq]
  · linear_combination 2*(ground b*excited b)^2*c * h
  · ring

theorem link (h : v^2+t^2=1) (b c s : ℝ) :
    (output v t * block b c s).trace =
      star (passed v t (left b)) ⬝ᵥ (transform b c s *ᵥ passed v t (right b)) := by
  rw [qubit_overlap h,output_eq h,block,Matrix.add_mul,Matrix.smul_mul,trace_add,
    trace_smul,nominal_trace,derivative_trace,Complex.real_smul,phasor]
  have h₁ : ground b / √2 * (excited b / √2) = ground b * excited b / 2 := by
    rw [div_mul_div_comm,← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_assoc 4 (ground b/√2),h₁,div_pow,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

end Encoder
end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.link
#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.block_cross
