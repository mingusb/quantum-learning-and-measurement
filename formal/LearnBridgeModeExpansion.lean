import LearnBridgeModeGram

/-!
# Absolutely convergent covariance series for every spectral law
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Spectrum

variable (P : Spectrum ι M)

local instance period_pos : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

def half (i j : ι) (n : ℤ) := (1/2:ℝ) • P.mode i j n

theorem doubled_modes (i j : ι) (n : ℤ) :
    AddCircle.fourierCoeff (doubled (P.kernel_continuous i j)) n = P.half i j (-n) := by
  rw [doubled_coeff,half,P.mode_fourier]

theorem half_summable (i j : ι) : Summable (P.half i j) :=
  (P.mode_summable i j).const_smul _

theorem half_series (i j : ι) (ht : t ∈ lags) :
    HasSum (fun n => P.half i j n * tone (-n) t) (damped (P.kernel i j) t) := by
  have hs : Summable (AddCircle.fourierCoeff (doubled (P.kernel_continuous i j))) := by
    simp_rw [funext (P.doubled_modes i j)]
    exact (P.half_summable i j).comp_injective neg_injective
  have h := AddCircle.hasSum_fourier_series_apply_of_summable hs
    (t : AddCircle (2:ℝ))
  have hh := (Equiv.neg ℤ).hasSum_iff.mpr h
  simpa only [Function.comp_def,Equiv.neg_apply,neg_neg,P.doubled_modes,
    fourier_tone,smul_eq_mul,doubled_eq _ ht] using hh

theorem expansion (i j : ι) : Dual.Expansion (P.kernel i j) (P.half i j) M :=
  ⟨P.kernel_continuous i j,P.kernel_bound i j,P.half_summable i j,fun _ => P.half_series i j⟩

variable (Q : Spectrum ι M)

def diff (i j : ι) (t : ℝ) := P.kernel i j t - Q.kernel i j t

theorem diff_bound (i j : ι) (t : ℝ) : ‖P.diff Q i j t‖ ≤ M + M :=
  (norm_sub_le _ _).trans (add_le_add (P.kernel_bound _ _ _) (Q.kernel_bound _ _ _))

theorem diff_expansion (i j : ι) :
    Dual.Expansion (P.diff Q i j) (fun n => P.half i j n - Q.half i j n) (M+M) := by
  refine ⟨(P.kernel_continuous i j).sub (Q.kernel_continuous i j),P.diff_bound Q i j,
    (P.half_summable i j).sub (Q.half_summable i j),fun t ht => ?_⟩
  simp only [sub_mul,damped,diff,smul_sub]
  exact (P.half_series i j ht).sub (Q.half_series i j ht)

#print axioms expansion
#print axioms diff_expansion

end Spectrum
end QuantumLearning.Stationary
