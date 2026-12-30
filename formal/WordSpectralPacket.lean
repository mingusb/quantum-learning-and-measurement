import WordSpectralMinimum

/-!
# A normalized finite sum of frequency components
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 160000

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [Fintype ι] {x : ι → ℝ} {v : ι → E}

def packet (x : ι → ℝ) (v : ι → E) (t : ℝ) := ∑ i, wave (x i) t • v i

def gram (v : ι → E) (i j : ι) := (⟪v i,v j⟫_ℂ).re

omit [Fintype ι] in
lemma gram_positive (v : ι → E) : PositiveSums (gram v) := by
  intro s
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (∑ i ∈ s, v i)
  rw [sum_inner] at h
  simp only [inner_sum,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at h
  have hh := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.ofReal_re] at hh
  exact (sq_nonneg _).trans_eq hh.symm

lemma wave_diff (x y t : ℝ) :
    conj (wave x t) * wave y t = wave (y-x) t := by
  rw [wave,wave,wave,← Complex.exp_conj,← Complex.exp_add,Complex.ofReal_sub]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  ring

lemma packet_inner (x : ι → ℝ) (v : ι → E) (s t : ℝ) :
    ⟪packet x v s,packet x v t⟫_ℂ =
    ∑ i, ∑ j, ⟪v i,v j⟫_ℂ * (conj (wave (x i) s) * wave (x j) t) := by
  rw [packet,packet,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem functional (hn : ∀ t, ‖packet x v t‖^2 = 1) (h : ℝ → ℝ) :
    ∑ i, ∑ j, gram v i j * h (x j - x i) = h 0 := by
  have hp (t : ℝ) : ∑ p : ι × ι, ⟪v p.1,v p.2⟫_ℂ * wave (x p.2-x p.1) t = 1 := by
    rw [Fintype.sum_prod_type]
    have ht := packet_inner x v t t
    simp only [wave_diff,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow,hn,Complex.ofReal_one] at ht
    exact ht.symm
  have he := constant_sum (ι:=ι × ι) (s:=Finset.univ) (c := fun p : ι × ι => ⟪v p.1,v p.2⟫_ℂ)
    (x := fun p : ι × ι => x p.2 - x p.1) hp (fun y => (h y : ℂ))
  simpa only [Fintype.sum_prod_type,Complex.re_sum,gram,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero] using congrArg Complex.re he

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.gram_positive
#print axioms QuantumLearning.WordSpectral.wave_diff
#print axioms QuantumLearning.WordSpectral.packet_inner
#print axioms QuantumLearning.WordSpectral.functional

