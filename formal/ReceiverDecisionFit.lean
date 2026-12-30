import ReceiverDecisionOptimal
import ReceiverLosslessTable
import ReceiverDirectional

/-!
# A uniform lower bound on the distance to any constant background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


theorem speed_nonneg (w : Fit) (ps : List Panel) : 0 ≤ blockSpeed w ps := by
  unfold blockSpeed
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact add_nonneg (add_nonneg (p.a.length_nonneg w)
    (mul_nonneg (by norm_num) (p.b.length_nonneg w))) (p.c.length_nonneg w)

theorem lossless_probe {f : Direction → ℝ → ℝ} {s : ℝ} {cap : ℕ} {ps : List Panel}
    (h : Lossless cap ps f s) (w : Fit) : Certified ((blockSpeed w ps)^2) (f (probe w)) s := by
  induction h with
  | done _ a => exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin h0 h1 _ _ l r =>
    exact l.mix r (sq_nonneg _) h0 h1
  | @read p ps y _ _ _ _ _ _ sett _ _ l r =>
    apply (l.sign r (sq_nonneg _)).weaken
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (settings_sup sett w) 2
    rw [sq_abs] at h1
    have he : blockSpeed w (p++ps) = blockSpeed w p + blockSpeed w ps := by
      simp only [blockSpeed,List.map_append,List.sum_append]
    rw [one_mul,he]
    nlinarith only [h1,mul_nonneg (speed_nonneg w p) (speed_nonneg w ps)]

theorem all_offsets (w : Fit) :
    (56794466232088:ℝ)*reference / units16 ≤ blockSpeed w template := by
  obtain ⟨f,s,hr,hs,hz,hp,hb⟩ := any_lossless.lower
  obtain ⟨_,a,hd,h⟩ := lossless_probe hr w
  have he : a = 1 := by simpa [probe] using hd.unique (hs (probe w))
  rw [he,hz,one_pow,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  apply le_of_sq_le_sq _ (speed_nonneg _ _)
  apply le_trans _ ((div_le_iff₀ hp).mpr (by linarith only [h]) :
    1/s ≤ (blockSpeed w template)^2)
  simpa only [precisionAt,Nat.cast_ofNat] using hb

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.speed_nonneg
#print axioms QuantumLearning.Receiver.Decision.lossless_probe
#print axioms QuantumLearning.Receiver.Decision.all_offsets

