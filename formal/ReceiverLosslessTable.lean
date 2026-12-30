import ReceiverLossless
import ReceiverCompetition
import ReceiverPerfect
import ReceiverEach

/-!
# The two lossless rows including unrestricted timing
-/

noncomputable section
namespace QuantumLearning.Receiver

variable {cap L U : ℕ} {fit : Point} {rs : List Radii} {sizes : List ℕ}

theorem lossless_bracket (h : Bracket (TimedFixed (100/100) template sizes) fit L U)
    (hsize : sizes.all (fun k => decide (k ≤ cap)) = true)
    (he : enclosed fit template (rs.map Radii.total) rs = true)
    (hu : rawPrice cap (rs.map Radii.total)*units16^2 ≤ (U*lowScale)^2) :
    Bracket (Lossless cap template) fit L U := by
  have ht : Ceiling (Lossless cap template) fit (rawPrice cap (rs.map Radii.total)) := by
    intro g t hg hs
    obtain ⟨_,a,hd,hb⟩ := hg.upper (enclosed_sound he)
    have ha : a = 1 := by simpa [residual] using hd.unique (hs (residual fit))
    rwa [ha,one_pow] at hb
  refine ⟨?_,ht.increase (Nat.cast_nonneg _) (to_upper units16_pos hu)⟩
  obtain ⟨f,s,⟨gs,hf,hl,hg⟩,hh⟩ := h.lower
  rw [show (100:ℝ)/100 = 1 by norm_num] at hg
  refine ⟨f,s,?_,hh⟩
  rw [← hf]
  apply timed_lossless hg
  rw [hl]
  simpa only [List.all_eq_true,decide_eq_true_eq] using hsize

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000

theorem any_lossless : Bracket (Lossless 200 template) perfectTiming.fit
    56794466232088 56794466303352 := by
  exact lossless_bracket (rs := perfectRadii) perfect_bracket
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem each_lossless : Bracket (Lossless 1 template) eachTiming.fit
    4637440222244 4637440228741 := by
  exact lossless_bracket (rs := eachRadii) each_bracket
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.lossless_bracket
#print axioms QuantumLearning.Receiver.any_lossless
#print axioms QuantumLearning.Receiver.each_lossless

