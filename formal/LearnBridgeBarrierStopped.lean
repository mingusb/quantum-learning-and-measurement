import LearnBridgeBarrierLoss

/-!
# Stopping the likelihood under the null at its first barrier crossing
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Crossing
open ProductTest Samples Real
open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I] {P Q : Law X}
    {A c p q s δ w : ℝ} {j r k N : ℕ}
    {Z O : Type} {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}

def update (P Q : Law X) (w : ℝ) (x : X) := w * P.p x / Q.p x

def cross (P Q : Law X) (w s : ℝ) (x : X) :=
  if exp s < update P Q w x then (1:ℝ) else 0

def kept (P Q : Law X) (w s : ℝ) (x : X) :=
  if exp s < update P Q w x then (0:ℝ) else update P Q w x

theorem valid (hw : 0 ≤ w) (P Q : Law X) (s : ℝ) (x : X) :
    kept P Q w s x ∈ Set.Icc (0:ℝ) (exp s) := by
  unfold kept
  split
  · exact ⟨le_rfl,(exp_pos _).le⟩
  next h =>
    exact ⟨div_nonneg (mul_nonneg hw (P.pos x)) (Q.pos x),le_of_not_gt h⟩

theorem preserves (hq : full Q) (hw : 0 ≤ w) (P : Law X) (s : ℝ) :
    Q.avg (kept P Q w s) ≤ w := by
  refine le_trans (b := ∑ x, w * P.p x) (sum_le_sum fun x _ => ?_) ?_
  · unfold kept
    split
    · rw [mul_zero]
      exact mul_nonneg hw (P.pos _)
    rw [update,mul_div_cancel₀ _ (hq x).ne']
  rw [← mul_sum,P.total,mul_one]

theorem increment (hp : full P) (hq : full Q) (hw : w ≤ exp s) {x : X}
    (h : exp (s+δ) < update P Q w x) : δ < ratio P Q x := by
  rw [exp_add,update,mul_div_assoc] at h
  have h' := h.trans_le (mul_le_mul_of_nonneg_right hw (div_pos (hp x) (hq x)).le)
  exact (lt_log_iff_exp_lt (div_pos (hp x) (hq x))).mpr (lt_of_mul_lt_mul_left h' (exp_pos _).le)

theorem markov (hp : full P) (hq : full Q) (hw : w ≤ exp s) (hd : 0 < δ) :
    P.avg (cross P Q w (s+δ)) ≤ (divergence P Q + 1) / δ := by
  rw [le_div_iff₀ hd,← Law.right]
  refine le_trans (P.mono ?_) (positive_mean hp hq)
  intro x
  unfold cross
  split
  · next h => simpa only [one_mul] using (increment hp hq hw h).le.trans (le_max_right 0 _)
  rw [zero_mul]
  exact le_max_left _ _

theorem split (hq : full Q) (hw : 0 ≤ w) (P : Law X) (s : ℝ)
    {d : X → ℝ} (hd : ∀ x, d x ≤ 1) :
    w * P.avg d ≤ Q.avg (fun x => kept P Q w s x * d x) + w * P.avg (cross P Q w s) := by
  rw [Law.avg,Law.avg,Law.avg,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold kept cross
  split
  · rw [zero_mul,mul_zero,zero_add,mul_one]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (P.pos x) (hd x)) hw
  rw [mul_zero,mul_zero,add_zero,← mul_assoc,← mul_assoc,update,mul_div_cancel₀ _ (hq x).ne']

#print axioms markov
#print axioms split

end Crossing
end QuantumLearning.Stationary.Info
