import WordFamilyTen

/-!
# Replacing the exponential by any function of a frequency difference
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {ι : Type}

def wave (x t : ℝ) := Complex.exp (Complex.I * (x:ℂ) * (t:ℂ))

lemma wave_zero (x : ℝ) : wave x 0 = 1 := by simp [wave]
lemma wave_origin (t : ℝ) : wave 0 t = 1 := by simp [wave]

lemma wave_deriv (x t : ℝ) :
    HasDerivAt (wave x) (Complex.I * (x:ℂ) * wave x t) t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (Complex.I * x)
  unfold wave
  simpa [mul_comm] using h.cexp

lemma modulate {s : Finset ι} {x : ι → ℝ} {c : ι → ℂ}
    (h : ∀ t, ∑ i ∈ s, c i * wave (x i) t = 0) (a t : ℝ) :
    ∑ i ∈ s, ((x i:ℂ)-a) * c i * wave (x i) t = 0 := by
  have hd := HasDerivAt.fun_sum (u:=s)
    (fun i _ => (wave_deriv (x i) t).const_mul (c i))
  simp_rw [h] at hd
  have he := hd.unique (hasDerivAt_const t (0:ℂ))
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [mul_zero]
  calc
    _ = (∑ i ∈ s, c i * (Complex.I * x i * wave (x i) t)) -
        Complex.I * a * ∑ i ∈ s, c i * wave (x i) t := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h,he,mul_zero,sub_zero]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.wave_zero
#print axioms QuantumLearning.WordSpectral.wave_origin
#print axioms QuantumLearning.WordSpectral.wave_deriv
#print axioms QuantumLearning.WordSpectral.modulate

