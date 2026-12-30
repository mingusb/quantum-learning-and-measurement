import ReceiverCoupledOutside

/-!
# A lower bound for the matched report against a refitted final readout
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

structure Test (rs : List Row) (δ c γ : ℝ) (K : Row → ℝ) : Prop where
  error : 0 ≤ δ
  value : 0 ≤ c
  factor : 0 ≤ γ
  common : ∀ r ∈ rs, Tag r δ c (K r)
  budget : bills δ c K rs < low^2
  variance : γ * (visibility 200)^2 * prices rs ≤ c^2

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}
variable {rs : List Row} {K : Row → ℝ}

variable {γ : ℝ}

theorem Test.compare (h : Test rs δ c γ K)
    (hp : List.Forall₂ (Envelope w) rs (grouped gs))
    (he : permitted (allowance δ) gs.flatten) (hn : gs.flatten.length = 200) (q : Fit) :
    γ * best (Survey arbitrary q [gs.flatten]) singleTiming.fit * noise w gs <
      total w gs ^ 2 := by
  have hs := common_bound h.error h.value h.common h.budget hp he
  have hv := weighted_noise (ratio_pos he).le he hp (fun _ hg => missing hn he hg)
  have hf := free_nonneg w gs.flatten
  have hx := mul_nonneg (mul_nonneg h.value reference_pos.le) hf
  have hγ := h.factor
  have hu := mul_le_mul_of_nonneg_left (free_best w q he) hγ
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (noise_nonneg _ _))
  rw [transmit,hn]
  calc
    _ = γ * (visibility 200)^2 * (free w gs.flatten)^2 *
        (noise w gs * ratio gs.flatten ^ 2) := by ring
    _ ≤ γ * (visibility 200)^2 * (free w gs.flatten)^2 * (prices rs * reference^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (γ * (visibility 200)^2 * prices rs) * (reference*free w gs.flatten)^2 := by ring
    _ ≤ c^2 * (reference*free w gs.flatten)^2 :=
      mul_le_mul_of_nonneg_right h.variance (sq_nonneg _)
    _ = (c*reference*free w gs.flatten)^2 := by ring
    _ < total w gs ^ 2 := pow_lt_pow_left₀ hs hx (by decide)

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.Test.compare

