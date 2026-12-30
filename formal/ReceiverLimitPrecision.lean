import ReceiverLimitPositive

/-!
# The precision ratio of the specified weights and an optimized final sign
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

structure Allowed (δ : ℝ) (gs : List (List Sample)) : Prop where
  order : grouped gs = selected
  source : old gs.flatten = template
  legal : permitted (allowance δ) gs.flatten
  same : consistent gs.flatten

def relative (w q : Fit) (gs : List (List Sample)) :=
  total w gs ^ 2 / (best (Survey arbitrary q [gs.flatten]) singleTiming.fit * noise w gs)

def ratios (w : Fit) (δ : ℝ) :=
  {x : ℝ | ∃ gs q, Allowed δ gs ∧ x = relative w q gs}

def worst (w : Fit) (δ : ℝ) := sInf (ratios w δ)

variable {δ c γ : ℝ} {w : Fit} {gs : List (List Sample)} {F : Row → ℝ}

theorem Allowed.positive (h : Allowed δ gs) (hd : δ ≤ 1/1000) (w q : Fit) :
    0 < best (Survey arbitrary q [gs.flatten]) singleTiming.fit * noise w gs :=
  mul_pos (positive_best q hd h.source h.legal) (noise_pos w h.order h.legal)

theorem Test.signal (ht : Test rows δ c γ F) (hw : Window storeFit.center storedRadius w)
    (h : Allowed δ gs) : 0 < total w gs := by
  have hp : List.Forall₂ (Envelope w) rows (grouped gs) := by
    rw [h.order]
    exact certified hw
  exact lt_of_le_of_lt (mul_nonneg (mul_nonneg ht.value reference_pos.le) (free_nonneg _ _))
    (common_bound ht.error ht.value ht.common ht.budget hp h.legal)

theorem Test.relative_bound (ht : Test rows δ c γ F)
    (hd : δ ≤ 1/1000) (hw : Window storeFit.center storedRadius w)
    (h : Allowed δ gs) (q : Fit) : γ < relative w q gs := by
  rw [relative,lt_div_iff₀ (h.positive hd w q),← mul_assoc]
  apply ht.compare _ h.legal (total_length h.source)
  rw [h.order]
  exact certified hw

theorem Test.realized (ht : Test rows δ c γ F)
    (hd : δ ≤ 1/1000) (hw : Window storeFit.center storedRadius w)
    (hm : ∀ v, planValue w selected ≤ planValue v selected)
    (h : Allowed δ gs) (q : Fit) :
    ∃ f s, Survey (prescribed w) q gs f s ∧ Selective f 1 ∧
      (∀ d, f d 0 = 0) ∧ 0 < s ∧
      relative w q gs = (1/s) / best (Survey arbitrary q [gs.flatten]) singleTiming.fit ∧
      γ < relative w q gs := by
  have ha := ht.signal hw h
  obtain ⟨f,hf,hc,hz⟩ := calibrated hw hm h.order h.legal ha q
  refine ⟨f,_,hf,hc,hz,div_pos (noise_pos w h.order h.legal) (pow_pos ha 2),?_,
    ht.relative_bound hd hw h q⟩
  rw [relative,div_div_eq_mul_div,one_mul,div_div,mul_comm (noise w gs)]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.Allowed.positive
#print axioms QuantumLearning.Receiver.Robust.Test.signal
#print axioms QuantumLearning.Receiver.Robust.Test.relative_bound
#print axioms QuantumLearning.Receiver.Robust.Test.realized

