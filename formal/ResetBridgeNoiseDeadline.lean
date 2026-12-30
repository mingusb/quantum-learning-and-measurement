import ResetBridgeNoiseStrength

/-!
# Visibility-dependent coherence and slope at one deadline
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


def kept (m : ℕ) (v : ℝ) := retained v (strength m v)
def slopeSize (m : ℕ) (v : ℝ) := strength m v * kept m v
def formula (m : ℕ) (v : ℝ) :=
  (m:ℝ)^2*v^2 / loss v * useLoss m v * (1-useLoss m v)^(m-1)

theorem kept_sq (hv : Valid v) (hm : 0 < m) :
    kept m v ^ 2 = 1-useLoss m v := by
  have hp := mul_nonneg (noise_pos hv).le (sq_nonneg (strength m v))
  apply mul_left_cancel₀ (show 1 + noise v * (strength m v)^2 ≠ 0 by linarith)
  rw [kept,retained_identity hv]
  linarith only [strength_sq hv hm]

theorem slope_sq (hv : Valid v) (hm : 0 < m) :
    slopeSize m v ^ 2 = v^2 / loss v * useLoss m v := by
  rw [slopeSize,mul_pow,kept_sq hv hm]
  apply mul_left_cancel₀ (noise_pos hv).ne'
  rw [← mul_assoc (noise v) (v^2/loss v),← mul_div_assoc,noise_loss hv,
    div_self (loss_pos hv).ne',one_mul]
  linarith only [strength_sq hv hm]

theorem reward_eq (hv : Valid v) (hm : 0 < m) :
    reward m (kept m v) (slopeSize m v) = formula m v := by
  rw [reward,mul_pow,mul_pow,slope_sq hv hm,pow_right_comm,kept_sq hv hm,formula]
  ring

theorem balanced (hv : Valid v) (hm : 0 < m) :
    (((m:ℝ)-1)*noise v*strength m v^2 ≤ 1) ∧
    (strength m v < 1 → ((m:ℝ)-1)*noise v*strength m v^2 = 1) := by
  have h₀ := strength_sq hv hm
  have hp := remainder hv m
  have h : ((m:ℝ)-1)*noise v*strength m v^2 * (1-useLoss m v) =
      ((m:ℝ)-1)*useLoss m v := by
    calc
      _ = ((m:ℝ)-1) * (noise v * (1-useLoss m v) * strength m v^2) := by ring
      _ = _ := by rw [h₀]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [h]
    linarith only [used_mul hm v]
  · intro hb
    apply mul_right_cancel₀ hp.ne'
    rw [h]
    linarith only [full_budget hv hm hb]

theorem stationary (hv : Valid v) (hm : 0 < m) :
    Stationary (uniform m 1) (uniform m (noise v)) (uniform m (strength m v)) := by
  intro i
  have h : signal (uniform m 1) (uniform m (strength m v)) =
      m * strength m v := by simp [signal,uniform]
  rw [h]
  unfold uniform
  rw [one_mul,show ((m:ℝ) * strength m v - strength m v)*noise v*strength m v =
    ((m:ℝ)-1)*noise v*strength m v^2 by ring]
  exact ⟨(strength_range hv hm).1,balanced hv hm⟩

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.kept_sq
#print axioms QuantumLearning.GuardedPhase.Visibility.reward_eq
#print axioms QuantumLearning.GuardedPhase.Visibility.stationary
