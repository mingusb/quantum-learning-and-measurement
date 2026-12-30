import ReceiverLock
import ReceiverPlan

/-!
# One check for both sides of a fixed-schedule experiment
-/

noncomputable section
namespace QuantumLearning.Receiver

def units16 : ℕ := 10000000000000000
theorem units16_pos : 0 < units16 := by decide +kernel

structure Timing where
  discount : ℕ
  fit : Point
  sizes : List ℕ
  lo : ℕ
  hi : ℕ
  numerator : ℕ
  batches : List Batch
  estimates : List Estimate

def Timing.valid (a : Timing) : Bool :=
  decide (0 < a.discount) && decide (a.discount ≤ 100) &&
  decide (0 < a.numerator) && decide (0 < a.batches.length) &&
  a.batches.all (Batch.good a.discount) &&
  decide ((concatenated a.batches).map Entry.input = template) &&
  decide (planSizes a.batches = a.sizes) &&
  centered (concatenated a.batches) a.numerator &&
  fits a.fit a.discount a.estimates (planGroups a.batches) &&
  decide (0 < expenses a.batches) &&
  decide ((a.lo*highScale)^2 * expenses a.batches ≤ a.numerator^2 * units16^2) &&
  decide (invoice a.estimates * units16^2 ≤ (a.hi*lowScale)^2)

def Timing.experiment (a : Timing) := TimedFixed (a.discount/100) template a.sizes

structure Bracket (P : Experiments) (fit : Point) (L U : ℕ) : Prop where
  lower : ∃ f s, P f s ∧ Selective f 1 ∧ (∀ d, f d 0 = 0) ∧ 0 < s ∧
    precisionAt L units16 ≤ 1/s
  upper : Ceiling P fit (precisionAt U units16)

set_option maxRecDepth 8000
set_option maxHeartbeats 1300000

theorem Timing.bounds {a : Timing} (h : a.valid = true) :
    Bracket a.experiment a.fit a.lo a.hi := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,_⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩ := h
  obtain ⟨f,s,hf,hs,h0,hp,hl⟩ :=
    calibrated_plan (show Ready a.discount a.numerator template a.batches from
      ⟨h1,h2,List.ne_nil_of_length_pos h3,h4,h5,h7⟩)
  rw [h6] at hf
  have hs' := to_lower units16_pos h9 h10
  rw [Nat.cast_pow] at hs'
  refine ⟨⟨f,s,hf,hs,h0,hp,hs'.trans hl⟩,?_⟩
  have hc := fixed_ceiling h8 ((input_flatten a.batches).trans h5) h6
  have hu := to_upper units16_pos h11
  intro g t hg ht
  have hh := hc g t hg ht
  have hv : 0 ≤ t - g (residual a.fit) 0 ^ 2 := by
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)))
      (zero_lt_one.trans_le hh)
  exact hh.trans (mul_le_mul_of_nonneg_left hu hv)

theorem Bracket.bounds {P : Experiments} {fit : Point} {l u : ℕ} (h : Bracket P fit l u) :
    precisionAt l units16 ≤ best P fit ∧ best P fit ≤ precisionAt u units16 := by
  obtain ⟨f,s,hf,hs,hz,_,hl⟩ := h.lower
  have hn : 0 ≤ precisionAt u units16 := sq_nonneg _
  refine ⟨hl.trans (h.upper.le_best hn ?_),h.upper.best_le hn⟩
  exact ⟨f,s,hf,hs,by rw [hz]; ring⟩

theorem Bracket.normalized_bounds {P : Experiments} {fit : Point} {l u : ℕ}
    (h : Bracket P fit l u) : (l:ℝ)/units16 ≤ normalized P fit ∧ normalized P fit ≤ (u:ℝ)/units16 :=
  ⟨le_normalized units16_pos h.bounds.1,normalized_le units16_pos h.bounds.2⟩

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.units16_pos
#print axioms QuantumLearning.Receiver.Timing.bounds
#print axioms QuantumLearning.Receiver.Bracket.bounds
#print axioms QuantumLearning.Receiver.Bracket.normalized_bounds

