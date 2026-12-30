import ReceiverLimitFigures

/-!
# Bounding the numerator of the precision ratio for the proposed error
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

variable {γ : ℝ}

theorem plan_ceiling (he : best Stored location = planValue w selected) :
    planValue w selected ≤ top * reference^2 := by
  rw [← he]
  refine stored_bracket.bounds.2.trans_eq ?_
  rw [precisionAt,top]
  norm_num only [units16,fiveHigh,Nat.cast_ofNat]
  ring

theorem scale_bounds_example (hw : Window storeFit.center storedRadius w)
    (he : best Stored location = planValue w selected) (hd : 0 ≤ δ) :
    total w (applied δ parts) ≤ ceilingSignal δ * reference^2 ∧
    floorNoise * reference^2 ≤ noise w (applied δ parts) := by
  have hp : List.Forall₂ (Envelope w) rows (grouped (applied δ parts)) := by
    rw [parts_plan]
    exact certified hw
  obtain ⟨h1,h2⟩ := five_changes hw hd (by rw [parts_flat]; exact point_valid) hp point_count
  refine ⟨?_,h2⟩
  rw [ceilingSignal,add_mul,total]
  exact add_le_add (plan_ceiling he) h1

theorem CeilingTest.example (h : CeilingTest δ γ)
    (hw : Window storeFit.center storedRadius w)
    (he : best Stored location = planValue w selected)
    (ha : 0 < total w (applied δ parts)) :
    total w (applied δ parts)^2 <
      γ * best (Survey arbitrary (0,0) [field δ points]) singleTiming.fit *
        noise w (applied δ parts) := by
  have hu := attainable h.eps h.one point_ticks (valid_small point_valid) point_mass point_centered
  obtain ⟨hs,hv⟩ := scale_bounds_example hw he h.eps
  have hr := reference_pos
  calc
    _ ≤ (ceilingSignal δ * reference^2)^2 := pow_le_pow_left₀ ha.le hs 2
    _ = ceilingSignal δ^2 * reference^4 := by ring
    _ < (γ * (singleBound Nsig signedPower δ)^2 * floorNoise) * reference^4 :=
      mul_lt_mul_of_pos_right h.strict (by positivity)
    _ = γ * (singleBound Nsig signedPower δ * reference)^2 * (floorNoise * reference^2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hu h.fee.le) hv
      (mul_nonneg noise_floor_pos.le (sq_nonneg _))
      (mul_nonneg h.fee.le ((sq_nonneg _).trans hu))

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.plan_ceiling
#print axioms QuantumLearning.Receiver.Robust.scale_bounds_example
#print axioms QuantumLearning.Receiver.Robust.CeilingTest.example

