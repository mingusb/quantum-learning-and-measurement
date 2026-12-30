import ReceiverStabilitySingle

/-!
# A bound valid for every randomized sign report
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

def charge (B : List Sample → ℝ) (gs : List (List Sample)) :=
  (gs.map fun ps => B ps ^ 2).sum

theorem charge_nonneg (B : List Sample → ℝ) (gs : List (List Sample)) : 0 ≤ charge B gs := by
  induction gs with
  | nil => exact le_rfl
  | cons p gs ih => exact add_nonneg (sq_nonneg _) ih

theorem Survey.bound (h : Survey law q gs f s) (d : Direction) (B : List Sample → ℝ)
    (hb : ∀ ps ∈ gs, ∀ y, Program law q ps y → |transmission ps*y d| ≤ B ps) :
    Certified (charge B gs) (f d) s := by
  induction h with
  | done a => exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin h0 h1 _ _ l r => exact (l hb).mix (r hb) (charge_nonneg _ _) h0 h1
  | @read p ps y _ _ _ _ _ hs _ _ l r =>
    have ht := fun u hu => hb u (List.mem_cons_of_mem p hu)
    apply ((l ht).sign (r ht) (charge_nonneg _ _)).weaken
    have hc := pow_le_pow_left₀ (abs_nonneg _) (hb p List.mem_cons_self y hs) 2
    rw [sq_abs] at hc
    have he : charge B (p::ps) = B p ^ 2 + charge B ps := rfl
    rw [he,add_comm]
    exact add_le_add_left hc _

theorem Survey.ceiling (d : Direction) (hd : d.signal = 1) (fit : Point)
    (B : List Sample → ℝ)
    (hb : ∀ ps ∈ gs, ∀ y, Program law q ps y → |transmission ps*y d| ≤ B ps) :
    Ceiling (Survey law q gs) fit (charge B gs) := by
  intro f s h hf
  obtain ⟨_,a,ha,hu⟩ := h.bound d B hb
  have he : a = 1 := by simpa [hd] using ha.unique (hf d)
  rw [he,one_pow,h.intercept d (residual fit)] at hu
  exact hu

theorem final_upper {δ : ℝ} (q : Fit) (h : permitted (allowance δ) ps)
    (hn : old ps = template) :
    Ceiling (Survey arbitrary q [ps]) singleTiming.fit (oneLimit δ ps ^ 2) := by
  have hc : charge (oneLimit δ) [ps] = oneLimit δ ps ^ 2 := by simp [charge]
  rw [← hc]
  apply Survey.ceiling (counter q) rfl
  intro us hu y hy
  rw [List.mem_singleton] at hu
  subst us
  exact estimate_changed h hn hy

theorem final_best {δ : ℝ} (q : Fit) (h : permitted (allowance δ) ps)
    (hn : old ps = template) :
    best (Survey arbitrary q [ps]) singleTiming.fit ≤ oneLimit δ ps ^ 2 :=
  (final_upper q h hn).best_le (sq_nonneg _)

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.charge_nonneg
#print axioms QuantumLearning.Receiver.Robust.Survey.bound
#print axioms QuantumLearning.Receiver.Robust.Survey.ceiling
#print axioms QuantumLearning.Receiver.Robust.final_upper
#print axioms QuantumLearning.Receiver.Robust.final_best

