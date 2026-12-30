import ReceiverJacobiEnd
import ReceiverJacobiDynamic
import ReceiverJacobiOther

/-!
# Bracketing the two optimized precisions on the Jacobi waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


def unrestricted := best (Report actual) refitted
def oneRead := best lastRead fitEnd

theorem free_bracket :
    fiveBound ≤ unrestricted ∧ unrestricted ≤ (cap:ℝ) := by
  refine ⟨?_,optimum_ceiling.best_le (Nat.cast_nonneg _)⟩
  obtain ⟨f,s,h,hs,hz,_,hl⟩ := five_available
  apply hl.trans
  refine optimum_ceiling.le_best (Nat.cast_nonneg _) ?_
  exact ⟨f,s,fixed_report h,hs,by rw [hz,zero_pow (by decide : 2 ≠ 0),sub_zero]⟩

theorem last_bracket :
    oneBound ≤ oneRead ∧ oneRead ≤ (capEnd:ℝ) := by
  refine ⟨?_,end_ceiling.best_le (Nat.cast_nonneg _)⟩
  obtain ⟨f,s,h,hs,hz,_,hl⟩ := one_available
  apply hl.trans
  refine end_ceiling.le_best (Nat.cast_nonneg _) ?_
  exact ⟨f,s,h,hs,by rw [hz,zero_pow (by decide : 2 ≠ 0),sub_zero]⟩

def infoLo := (1+gainLo)^2 * (low * (lowScale:ℝ))^2
def infoHi := (1+gainHi)^2 * (top * (highScale:ℝ)^2)

theorem info_bounds {w : Fit} (hw : optimal w) :
    infoLo ≤ info w ∧ info w ≤ infoHi := by
  have hh := reference_pos
  have hp := selected_pos w
  have ha : 0 < 1 + gainLo := by norm_num [gainLo]
  obtain ⟨hb,hc⟩ := slope_band hw
  have hl : (low*(lowScale:ℝ))^2 ≤ planValue w selected := by
    have hz : 0 < low := by norm_num [low]
    exact le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left scale_bounds.1 hz.le) 2) (five_lower w)
  have hu : planValue w selected ≤ top * (highScale:ℝ)^2 :=
    (plan_ceiling hw.2.2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le scale_bounds.2 2) (by norm_num [top]))
  exact ⟨mul_le_mul (pow_le_pow_left₀ ha.le hb.le 2) hl (sq_nonneg _) (sq_nonneg _),
    mul_le_mul (pow_le_pow_left₀ (ha.trans hb).le hc.le 2) hu hp.le (sq_nonneg _)⟩

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.free_bracket
#print axioms QuantumLearning.Receiver.Robust.Jacobi.last_bracket
#print axioms QuantumLearning.Receiver.Robust.Jacobi.info_bounds

