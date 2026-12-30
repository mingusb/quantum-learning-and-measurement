import WordSpectralOverlap

/-!
# A sharp velocity bound for the same normalized family
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Real
variable [Fintype ι] {x : ι → ℝ} {v : ι → E} {b : ℝ}

lemma velocity (x : ι → ℝ) (v : ι → E) :
    HasDerivAt (packet x v) (∑ i, (Complex.I * (x i:ℂ)) • v i) 0 := by
  unfold packet
  simpa only [wave_zero,mul_one] using HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (wave_deriv (x i) 0).smul_const (v i))

lemma energy (x : ι → ℝ) (v : ι → E) :
    ‖deriv (packet x v) 0‖^2 = ∑ i, ∑ j, gram v i j * (x i * x j) := by
  rw [(velocity x v).deriv]
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (∑ i, (Complex.I * (x i:ℂ)) • v i)
  rw [sum_inner] at h
  simp only [inner_sum,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at h
  have hh := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.ofReal_re] at hh
  rw [← hh]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [inner_smul_left, inner_smul_right, Complex.mul_re,Complex.mul_im,gram]
  ring

lemma bridge_kernel (b x y : ℝ) :
    b^2 - b * |y-x| - x*y = min (b+x) (b+y) * min (b-x) (b-y) := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_left (by linarith),
      min_eq_right (by linarith)]
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_right (by linarith),
    min_eq_left (by linarith)]
  ring

theorem bounded_energy (hn : ∀ t, ‖packet x v t‖^2 = 1) (hx : ∀ i, |x i| ≤ b) :
    ‖deriv (packet x v) 0‖^2 ≤ b^2 := by
  have h := functional hn (fun d => b^2-b*|d|)
  simp only [abs_zero,mul_zero,sub_zero] at h
  have hp := ((gram_positive v).weight (fun i => b+x i)
    (fun i => by linarith [abs_le.mp (hx i)])).weight (fun i => b-x i)
    (fun i => by linarith [abs_le.mp (hx i)]) Finset.univ
  rw [energy,← h,← sub_nonneg]
  refine hp.trans (le_of_eq ?_)
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub,bridge_kernel,mul_assoc]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.velocity
#print axioms QuantumLearning.WordSpectral.energy
#print axioms QuantumLearning.WordSpectral.bridge_kernel
#print axioms QuantumLearning.WordSpectral.bounded_energy

