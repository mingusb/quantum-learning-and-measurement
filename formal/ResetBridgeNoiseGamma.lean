import ResetBridgeNoiseInput

/-!
# The angle realizing the optimal loss, and the preparation strength
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


def gamma (m : ℕ) (v : ℝ) := Real.arccos (kept m v)
def runSin (m : ℕ) (v : ℝ) := slopeSize m v / v

theorem range (hv : Valid v) (hm : 0 < m) : strength m v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(strength_range hv hm).1.le,(strength_range hv hm).2⟩

theorem kept_pos (hv : Valid v) (m : ℕ) : 0 < kept m v := by
  unfold kept retained
  have := noise_pos hv
  positivity

theorem kept_bounds (hv : Valid v) (hm : 0 < m) : v ≤ kept m v ∧ kept m v ≤ 1 := by
  have hp := kept_pos hv m
  have hu : useLoss m v ≤ 1-v^2 := min_le_left _ _
  have he := kept_sq hv hm
  constructor
  · nlinarith only [hp,hu,he]
  · nlinarith only [use_pos hv hm,he]

theorem gamma_mem (hv : Valid v) (hm : 0 < m) :
    gamma m v ∈ Set.Icc 0 (Real.arccos v) :=
  ⟨Real.arccos_nonneg _,Real.arccos_le_arccos (kept_bounds hv hm).1⟩

theorem cos_gamma (hv : Valid v) (hm : 0 < m) : Real.cos (gamma m v) = kept m v :=
  Real.cos_arccos (by linarith only [kept_pos hv m]) (kept_bounds hv hm).2

theorem sin_gamma (hv : Valid v) (hm : 0 < m) :
    Real.sin (gamma m v) = √(useLoss m v) := by
  rw [gamma,Real.sin_arccos,kept_sq hv hm,sub_sub_cancel]

theorem square (hv : Valid v) (hm : 0 < m) :
    Real.sin (gamma m v)^2 = useLoss m v := by
  rw [sin_gamma hv hm,Real.sq_sqrt (use_pos hv hm).le]

theorem run (hv : Valid v) (m : ℕ) :
    v * runSin m v = strength m v * kept m v := mul_div_cancel₀ _ hv.1.ne'

theorem phase_sine (hv : Valid v) (hm : 0 < m) :
    runSin m v * amplitude v = Real.sin (gamma m v) := by
  have hp : 0 ≤ runSin m v := div_nonneg
    (mul_nonneg (range hv hm).1 (kept_pos hv m).le) hv.1.le
  have he : (runSin m v * amplitude v)^2 = Real.sin (gamma m v)^2 := by
    rw [runSin,mul_pow,div_pow,slope_sq hv hm,square hv hm,amplitude_sq (valid_sq hv)]
    change _ * loss v = _
    have := hv.1
    have := loss_pos hv
    field_simp
  exact (sq_eq_sq₀ (mul_nonneg hp (amplitude_pos hv).le)
    (by rw [sin_gamma hv hm]; exact Real.sqrt_nonneg _)).mp he

theorem velocity (hv : Valid v) (hm : 0 < m) :
    slopeSize m v = v * Real.sin (gamma m v) / amplitude v := by
  rw [← phase_sine hv hm,← mul_assoc,run hv, mul_div_cancel_right₀ _ (amplitude_pos hv).ne']
  rfl

theorem tangent (hv : Valid v) (hm : 0 < m) :
    strength m v = v * Real.tan (gamma m v) / amplitude v := by
  rw [Real.tan_eq_sin_div_cos,cos_gamma hv hm,← phase_sine hv hm]
  have hh := run hv m
  have := amplitude_pos hv
  have := kept_pos hv m
  field_simp
  linarith only [hh]

end Encoder
end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.phase_sine
#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.tangent
