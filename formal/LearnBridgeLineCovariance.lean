import LearnBridgeLineSpectrum

/-!
# Equality of the classical covariance and the ordered spectral kernel
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick
open scoped Classical

def sample (z : Line) (g : Seed) (t : ℝ) := √z.2 * waveAt g z.1 t

theorem linear_centered (v w : ℝ) :
    (∫ g, (g.1*v + g.2*w) ∂seeds) = 0 := by
  have h₁ : Integrable (fun g : Seed => g.1) seeds := by simpa using (normal_power 1).comp_fst normal
  have h₂ : Integrable (fun g : Seed => g.2) seeds := by simpa using (normal_power 1).comp_snd normal
  rw [integral_add (h₁.mul_const v) (h₂.mul_const w),integral_mul_const,integral_mul_const]
  have h₃ := cross_mean 1 0
  have h₄ := cross_mean 0 1
  simp [cross,normal] at h₃ h₄
  simp [h₃,h₄,normal,seeds]

theorem cross_zero : (∫ g, cross 1 1 g ∂seeds) = 0 := by
  simp [cross_mean,normal]

theorem linear_covariance (v w x y : ℝ) :
    (∫ g, (g.1*v + g.2*w)*(g.1*x + g.2*y) ∂seeds) = v*x + w*y := by
  have he (g : Seed) : (g.1*v + g.2*w)*(g.1*x + g.2*y) =
      cross 2 0 g * (v*x) + cross 0 2 g * (w*y) + cross 1 1 g * (v*y+w*x) := by
    unfold cross
    ring
  simp_rw [he]
  have h₁ : Integrable (fun g => cross 2 0 g * (v*x) + cross 0 2 g * (w*y)) seeds :=
    ((cross_int _ _).mul_const _).add ((cross_int _ _).mul_const _)
  rw [integral_add h₁ ((cross_int _ _).mul_const _),
    integral_add ((cross_int _ _).mul_const _) ((cross_int _ _).mul_const _)]
  simp_rw [integral_mul_const]
  rw [cross_zero]
  simp [cross_mean,normal_two]

theorem sample_zero (z : Line) (t : ℝ) : (∫ g, sample z g t ∂seeds) = 0 := by
  simp only [sample,waveAt_eq,integral_const_mul,linear_centered,mul_zero]

theorem sample_cov {z : Line} (ha : 0 ≤ z.2) (t r : ℝ) :
    (∫ g, sample z g t * sample z g r ∂seeds) =
      z.2 * Real.cos (freq z.1*(t-r)) := by
  simp only [sample,mul_mul_mul_comm (√z.2) _ (√z.2),← sq,Real.sq_sqrt ha,
    waveAt_eq,integral_const_mul,linear_covariance,freq,mul_sub,Real.cos_sub]

theorem paired_kernel (i : ι) {z : Line} (h : admissible M s z) (t : ℝ) :
    (spike i h).kernel i i t = ((z.2 * Real.cos (freq z.1*t) : ℝ) : ℂ) := by
  simp only [kernel,spike_entry,mul_one]
  change (∫ w, wave (-w) t ∂paired z.1 z.2) = _
  rw [pair_integral z.1 h.1,neg_neg,← wave_conj]
  have he : Real.cos (freq z.1*t) = (wave (freq z.1) t).re := by
    simp only [wave,mul_right_comm _ Complex.I,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]
  rw [he,Complex.ofReal_mul,Complex.re_eq_add_conj,Complex.real_smul,Complex.real_smul]
  push_cast
  ring

theorem covariance (i j k : ι) {z : Line} (h : admissible M s z) (t r : ℝ) :
    (spike i h).kernel j k (t-r) =
      ((∫ g, (if j = i then sample z g t else 0) *
        (if k = i then sample z g r else 0) ∂seeds : ℝ) : ℂ) := by
  by_cases hj : j = i
  · by_cases hk : k = i
    · simp [hj,hk,paired_kernel,sample_cov h.1]
    simp [hk,kernel,entry,spike]
  simp [hj,kernel,entry,spike]

#print axioms sample_zero
#print axioms covariance

end Lines
end QuantumLearning.Stationary
