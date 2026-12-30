import ReceiverFullBlock
import ReceiverNecessity

/-!
# A single protected readout attains the full adaptive optimum
-/

noncomputable section
namespace QuantumLearning.Receiver

variable {w : Fit} {ps : List Panel} {f : Direction → ℝ → ℝ} {s : ℝ}

theorem fullPrice_nonneg (w : Fit) : 0 ≤ fullPrice w := sq_nonneg _

theorem Protocol.every_bound (h : Protocol 200 ps f s) (he : ps = template)
    (hw : Window protectedFit.center protectedRadius w) :
    Certified (fullPrice w) (f (probe w)) s := by
  induction h with
  | done => exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin ha hb _ _ il ir => exact (il he).mix (ir he) (fullPrice_nonneg _) ha hb
  | @measure n m ps B hn _ f s hc _ =>
    by_cases hk : 200 ≤ n
    · exact measure_final B w hc he hk
    have hl := congrArg List.length he
    rw [List.length_append,List.length_ofFn,template_size] at hl
    have ha := Protocol.measure (limit := 199) B hn (by omega)
      (fun y => (hc y).limit_of_length (by omega))
    rw [he] at ha
    exact (cut_shift ha hw).weaken (split_strict w).le

theorem protected_optimal_bound (hw : Window protectedFit.center protectedRadius w) :
    Ceiling Protected protectedFit (fullPrice w) := by
  intro f s h hd
  obtain ⟨_,a,ha,hb⟩ := h.every_bound rfl hw
  have he : a = 1 := by simpa [probe] using ha.unique (hd (probe w))
  rwa [he,one_pow,h.nominal (probe w) (residual protectedFit)] at hb

theorem protected_exact :
    ∃ w, Inside protectedFit.center protectedRadius w ∧
      (∀ v, fullSlope w ≤ fullSlope v) ∧
      Ceiling Protected protectedFit (fullPrice w) ∧
      Achieves (fullSlope w) ∧ splitPrice < fullPrice w ∧
      best Protected protectedFit = fullPrice w := by
  obtain ⟨w,hw,hm,ha⟩ := protected_one
  have hc := protected_optimal_bound hw.closed
  exact ⟨w,hw,hm,hc,ha,split_strict w,
    le_antisymm (hc.best_le (fullPrice_nonneg w))
      (hc.le_best (fullPrice_nonneg w) (ha.feasible _))⟩

theorem one_best_readout :
    ∃ a, Achieves a ∧ best Protected protectedFit = a^2 := by
  obtain ⟨w,_,_,_,ha,_,he⟩ := protected_exact
  exact ⟨fullSlope w,ha,he⟩

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.fullPrice_nonneg
#print axioms QuantumLearning.Receiver.Protocol.every_bound
#print axioms QuantumLearning.Receiver.protected_optimal_bound
#print axioms QuantumLearning.Receiver.protected_exact
#print axioms QuantumLearning.Receiver.one_best_readout

