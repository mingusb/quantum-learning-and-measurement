import ReceiverUniqueTiming

/-!
# Reducing an adaptive schedule to a single upper-bounding path
-/

noncomputable section
namespace QuantumLearning.Receiver

variable {ps : List Panel} {f : Direction → ℝ → ℝ} {s : ℝ}

theorem Report.nominal (h : Report ps f s) (d e : Direction) : f d 0 = f e 0 := by
  induction h with
  | done => rfl
  | coin _ _ _ _ il ir => simp only [mix,il,ir]
  | read _ _ _ _ il ir => simp only [signMean,mul_zero,il,ir]

theorem complete_path (ps : List Panel) : ∃ gs, Proper gs ∧ gs.flatten = ps := by
  by_cases he : ps = []
  · exact ⟨[],by simp [Proper],he.symm⟩
  · exact ⟨[ps],by simp [Proper,he],by simp⟩

theorem Report.path (h : Report ps f s) (w : Fit) :
    ∃ gs, Proper gs ∧ gs.flatten = ps ∧ Certified (planValue w gs) (f (probe w)) s := by
  induction h with
  | done ps c =>
    obtain ⟨gs,hg,he⟩ := complete_path ps
    exact ⟨gs,hg,he,by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin h0 h1 _ _ il ir =>
    obtain ⟨a,ha,hea,hf⟩ := il
    obtain ⟨b,hb,heb,hg⟩ := ir
    rcases le_total (planValue w a) (planValue w b) with hu|hu
    · exact ⟨b,hb,heb,(hf.weaken hu).mix hg (plan_nonneg _ _) h0 h1⟩
    · exact ⟨a,ha,hea,hf.mix (hg.weaken hu) (plan_nonneg _ _) h0 h1⟩
  | @read p t y f g s r hn sett _ _ il ir =>
    obtain ⟨a,ha,hea,hf⟩ := il
    obtain ⟨b,hb,heb,hg⟩ := ir
    have step {q : List (List Panel)} (hq : Proper q) (he : q.flatten = t)
        (hl : Certified (planValue w q) (f (probe w)) s)
        (hr : Certified (planValue w q) (g (probe w)) r) :
        Proper (p::q) ∧ (p::q).flatten = p ++ t ∧ Certified (planValue w (p::q))
          (signMean (visibility p.length) (y (probe w)) (f (probe w)) (g (probe w))) ((s+r)/2) := by
      refine ⟨by rw [Proper,List.forall_mem_cons]; exact ⟨hn,hq⟩,
        by rw [List.flatten_cons,he],?_⟩
      apply (hl.sign hr (plan_nonneg _ _)).weaken
      have hx := pow_le_pow_left₀ (abs_nonneg _) (settings_sup sett w) 2
      rw [sq_abs] at hx
      change _ ≤ (visibility p.length * blockSpeed w p)^2 + planValue w q
      rw [add_comm,mul_pow,mul_pow]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) _
    rcases le_total (planValue w a) (planValue w b) with hu|hu
    · exact ⟨_,step hb heb (hf.weaken hu) hg⟩
    · exact ⟨_,step ha hea hf (hg.weaken hu)⟩

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Report.nominal
#print axioms QuantumLearning.Receiver.complete_path
#print axioms QuantumLearning.Receiver.Report.path

