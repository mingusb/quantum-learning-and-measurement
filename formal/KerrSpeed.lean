import KerrInvariant

/-!
# The relative speed determined by the incoming scalar product
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def product (u v : Momentum) := (normSq (plus u v) - normSq u - normSq v) / 2
def relativeGamma := -product (source 6) (source (-6))
def speedKms := 299792.458 * Real.sqrt (1 - 1/relativeGamma^2)

theorem boost_pair : relativeGamma = 2*invariant^2-1 := by
  unfold relativeGamma product
  rw [(incoming_state (.inl rfl)).shell,(incoming_state (.inr rfl)).shell]
  change -((normSq total - -1 - -1)/2) = _
  rw [total_norm]
  ring

theorem speed_kms : speedKms ∈ Ioo 946.709468 946.709470 := by
  have hl : 1.0000049861494152 < relativeGamma := by
    rw [boost_pair,mass_identity]; linarith only [gap_range.1]
  have hu : relativeGamma < 1.0000049861494162 := by
    rw [boost_pair,mass_identity]; linarith only [gap_range.2]
  have hp : 1 < relativeGamma^2 := by nlinarith
  have hl' : 1.0000049861494152^2 < relativeGamma^2 := by nlinarith
  have hu' : relativeGamma^2 < 1.0000049861494162^2 := by nlinarith
  have hp' : 0 < relativeGamma^2 := zero_lt_one.trans hp
  have hm : 0 < 1 - 1 / relativeGamma^2 :=
    sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))
  have he : speedKms^2 = 299792.458^2 * (1-1/relativeGamma^2) := by
    unfold speedKms
    rw [mul_pow,Real.sq_sqrt hm.le]
  have hr : 0 < speedKms := by unfold speedKms; positivity
  have h₁ : 946.709468^2 < speedKms^2 := by
    rw [he]
    field_simp
    linarith only [hl']
  have h₂ : speedKms^2 < 946.709470^2 := by
    rw [he]
    field_simp
    linarith only [hu']
  constructor <;> nlinarith only [h₁,h₂,hr]

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.boost_pair
#print axioms QuantumLearning.Tidal.Flow.speed_kms

