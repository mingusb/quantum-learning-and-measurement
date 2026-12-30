import ReceiverLimitFinal

/-!
# Transferring a centered single-readout design to every perturbed waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem adjustment {ys : List Sample} {y : Direction → ℝ} {ε : ℝ}
    (h : Settings (old ys) y) (he : permitted ε ys) (q : Fit) :
    ∃ e, |e| ≤ (ys.length:ℝ)*(6*ε) ∧
      Program arbitrary q ys (fun d => y (shift q d) + d.signal*e) := by
  induction ys generalizing y with
  | nil =>
    cases h
    refine ⟨0,by simp,?_⟩
    simp only [mul_zero,add_zero]
    exact .nil
  | cons p ys ih =>
    change Settings (p.old :: old ys) y at h
    cases h with
    | @cons _ _ y z ht =>
      obtain ⟨e,hh,hp⟩ := ih ht (permitted_tail he)
      refine ⟨delta z p + e,?_,?_⟩
      · rw [List.length_cons,Nat.cast_add_one]
        exact (abs_add_le _ _).trans ((add_le_add (rate_error (he _ List.mem_cons_self) _) hh
          ).trans_eq (by ring))
      · have ha := Program.cons (p := p) z (show arbitrary p.old z from trivial) hp
        convert ha using 1
        funext d
        simp only [split_rate]
        ring

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.adjustment

