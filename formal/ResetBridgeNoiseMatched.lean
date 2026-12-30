import ResetBridgeNoiseLink

/-!
# Matched branch responses and the local derivative of the explicit arm
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


def design (m : ℕ) (v : ℝ) :=
  block (strength m v) (kept m v) (runSin m v)

theorem valid (hv : Valid v) (hm : 0 < m) :
    cross channelSpace (design m v) := by
  apply block_cross (range hv hm) (on_circle (valid_sq hv)) (run hv m)
  rw [phase_sine hv hm,← cos_gamma hv hm,Real.cos_sq_add_sin_sq]

lemma pure (h : v^2+t^2=1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    star (passed v t (left b)) ⬝ᵥ passed v t (left b) = 1 :=
  (preserved (unitary (unit h)) _ _).trans (normalized hb).1

theorem matched (hv : Valid v) (hm : 0 < m) :
    (output v (amplitude v) * design m v).trace = wave (gamma m v) ∧
    (output v (-amplitude v) * design m v).trace = wave (-gamma m v) := by
  have h := on_circle (valid_sq hv)
  have ht : v^2 + (-amplitude v)^2 = 1 := by rw [neg_sq,h]
  obtain ⟨hp,hn⟩ := identify hv hm
  unfold correction plus at hp
  unfold correction minus at hn
  rw [design,link h,link ht,hp,hn,dotProduct_smul,dotProduct_smul,
    pure h (range hv hm),pure ht (range hv hm),smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

open Reset.Labels

theorem arm (hv : Valid v) (hm : 0 < m) :
    Arm v (design m v) (kept m v) (slopeSize m v) := by
  obtain ⟨hp,hn⟩ := matched hv hm
  rw [wave_eq,phasor] at hp hn
  rw [Real.sin_neg,Real.cos_neg] at hn
  refine ⟨valid hv hm,?_,?_⟩
  · rw [← hidden_nominal hv]
    simp only [Source.X,hidden,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
      Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,Complex.real_smul,hp,hn,
      cos_gamma hv hm]
    push_cast
    ring
  · rw [← hidden_derivative hv,velocity hv hm]
    simp only [Source.D,hidden,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
      Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,Complex.real_smul,hp,hn]
    push_cast
    ring

end Encoder
end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.matched
#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.arm
