import LearnBridgeDirectAtom
import LearnBridgeDirectEntropy

/-!
# An interior variance and the two normal laws at distance K ε on either side
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info.Direct
open scoped Classical
open Lines Bands Spectrum Wick
open Wick.Readout

variable {ι : Type} [Fintype ι] {M s g G a b : ℝ}

variable {b₀ K ε : ℝ}

structure DCWindow (M b₀ K ε : ℝ) : Prop where
  center : 0 < b₀
  scale : 0 < K
  accuracy : 0 < ε
  lower : b₀/2 ≤ b₀ - K*ε
  upper : b₀ + K*ε ≤ M

theorem dc_window (hb : 0 < b₀) (hm : b₀ < M) (hK : 0 < K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), DCWindow M b₀ K ε := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (div_pos (half_pos hb) hK)),
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (div_pos (sub_pos.mpr hm) hK))] with ε he hv hw
  exact ⟨hb,hK,he,by linarith [(le_div_iff₀ hK).mp hv],by linarith [(le_div_iff₀ hK).mp hw]⟩

def dcCost (b₀ K : ℝ) := 8*K^2 / b₀^2

theorem dcCost_pos (hb : 0 < b₀) (hK : 0 < K) : 0 < dcCost b₀ K := by
  unfold dcCost
  positivity

namespace DCWindow
variable (h : DCWindow M b₀ K ε)
include h

theorem ordered : b₀ - K*ε < b₀ + K*ε := by linarith [mul_pos h.scale h.accuracy]

theorem low_pos : 0 < b₀ - K*ε := (half_pos h.center).trans_le h.lower

theorem high_pos : 0 < b₀ + K*ε := h.low_pos.trans h.ordered

def low : ℝ≥0 := ⟨b₀ - K*ε,h.low_pos.le⟩
def high : ℝ≥0 := ⟨b₀ + K*ε,h.high_pos.le⟩

theorem values : (h.low:ℝ) = b₀ - K*ε ∧ (h.high:ℝ) = b₀ + K*ε := ⟨rfl,rfl⟩

theorem low_ne : h.low ≠ 0 := NNReal.coe_ne_zero.mp h.low_pos.ne'

theorem high_ne : h.high ≠ 0 := NNReal.coe_ne_zero.mp h.high_pos.ne'

theorem low_allowed (hs : 0 < s) : admissible M s (0,b₀ - K*ε) :=
  dc_admissible hs h.low_pos.le (h.ordered.le.trans h.upper)

theorem high_allowed (hs : 0 < s) : admissible M s (0,b₀ + K*ε) :=
  dc_admissible hs h.high_pos.le h.upper

theorem charge_le : charge h.low h.high ≤ dcCost b₀ K * ε^2 := by
  refine (dc_charge_ceiling (v := h.low) (w := h.high) h.center h.lower
    (h.lower.trans h.ordered.le)).trans_eq ?_
  rw [h.values.1,h.values.2,dcCost]
  ring

theorem kl :
    ENNReal.ofReal (K^2/(2*M^2)*ε^2) ≤ klDiv (field h.low) (field h.high) ∧
    klDiv (field h.low) (field h.high) ≤ ENNReal.ofReal (dcCost b₀ K * ε^2) := by
  refine ⟨?_,(field_price h.low_ne h.high_ne).trans (ENNReal.ofReal_le_ofReal h.charge_le)⟩
  refine le_trans (le_of_eq ?_) (dc_kl_floor h.low_ne h.high_ne (h.ordered.le.trans h.upper) h.upper)
  rw [h.values.1,h.values.2]
  congr 1
  ring

#print axioms dc_window
#print axioms dcCost_pos
#print axioms ordered
#print axioms low_pos
#print axioms high_pos
#print axioms values
#print axioms low_ne
#print axioms high_ne
#print axioms low_allowed
#print axioms high_allowed
#print axioms charge_le
#print axioms kl

end DCWindow
end QuantumLearning.Stationary.Info.Direct
