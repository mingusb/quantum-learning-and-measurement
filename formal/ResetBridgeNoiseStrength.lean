import ResetBridgeNoiseJoint

/-!
# Optimal strength for a prescribed lifetime
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


def loss (v : ℝ) := 1-v^2

def useLoss (m : ℕ) (v : ℝ) := min (loss v) (1/(m:ℝ))

def strength (m : ℕ) (v : ℝ) :=
  √(useLoss m v / (noise v * (1-useLoss m v)))

theorem loss_pos (hv : Valid v) : 0 < loss v := Fringe.positive hv

theorem loss_lt (hv : Valid v) : loss v < 1 := sub_lt_self _ (sq_pos_of_pos hv.1)

theorem Visible.loss_range (hv : Visible v) : 0 ≤ loss v ∧ loss v ≤ 1 :=
  ⟨sub_nonneg.mpr hv.square,sub_le_self _ (sq_nonneg _)⟩

theorem use_pos (hv : Valid v) (hm : 0 < m) : 0 < useLoss m v :=
  lt_min (loss_pos hv) (by positivity)

theorem remainder (hv : Valid v) (m : ℕ) : 0 < 1-useLoss m v :=
  sub_pos.mpr ((min_le_left _ _).trans_lt (loss_lt hv))

theorem used_mul (hm : 0 < m) (v : ℝ) : useLoss m v * m ≤ 1 :=
  (le_div_iff₀ (by positivity : 0 < (m:ℝ))).mp (min_le_right _ _)

theorem noise_loss (hv : Valid v) : noise v * v^2 = loss v :=
  div_mul_cancel₀ _ (sq_pos_of_pos hv.1).ne'

theorem use_le (hv : Valid v) (m : ℕ) :
    useLoss m v ≤ noise v * (1-useLoss m v) := by
  have hu : useLoss m v ≤ loss v := min_le_left _ _
  have hr : v^2 ≤ 1-useLoss m v := by unfold loss at hu; linarith
  exact hu.trans ((noise_loss hv).symm.trans_le (mul_le_mul_of_nonneg_left hr (noise_pos hv).le))

theorem strength_range (hv : Valid v) (hm : 0 < m) :
    0 < strength m v ∧ strength m v ≤ 1 := by
  have hd := mul_pos (noise_pos hv) (remainder hv m)
  exact ⟨Real.sqrt_pos.mpr (div_pos (use_pos hv hm) hd),
    Real.sqrt_le_one.mpr ((div_le_one hd).mpr (use_le hv m))⟩

theorem strength_sq (hv : Valid v) (hm : 0 < m) :
    noise v * (1-useLoss m v) * strength m v ^ 2 = useLoss m v := by
  have hd := mul_pos (noise_pos hv) (remainder hv m)
  rw [strength,Real.sq_sqrt (div_pos (use_pos hv hm) hd).le,mul_div_cancel₀ _ hd.ne']

theorem strength_one (hv : Valid v) (hm : 0 < m) (hu : useLoss m v = loss v) :
    strength m v = 1 := by
  have h := strength_sq hv hm
  rw [hu,show 1-loss v = v^2 by unfold loss; ring,noise_loss hv] at h
  have hh := (mul_left_cancel₀ (loss_pos hv).ne' (h.trans (mul_one _).symm))
  nlinarith only [hh,(strength_range hv hm).1]

theorem full_budget (hv : Valid v) (hm : 0 < m) (hb : strength m v < 1) :
    useLoss m v * m = 1 := by
  have hh : ¬ loss v ≤ 1/(m:ℝ) := fun h =>
    hb.ne (strength_one hv hm (min_eq_left h))
  rw [useLoss,min_eq_right (not_le.mp hh).le,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.strength_sq
#print axioms QuantumLearning.GuardedPhase.Visibility.strength_one
#print axioms QuantumLearning.GuardedPhase.Visibility.full_budget
