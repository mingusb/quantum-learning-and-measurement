import LearnBridgeDirectWindow
import LearnBridgeDirectSeparation

/-!
# From the pair of constant fields to an adaptive sample lower bound
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info.Direct
open scoped Classical
open Lines Bands Spectrum Wick
open Wick.Readout

variable {ι : Type} [Fintype ι] {M s g G a b : ℝ}

open ProductTest Calibration

variable {b₀ K ε p : ℝ} {r N : ℕ} {d : Option BinaryDevice} {i : ι}

def dcSample (b₀ K p : ℝ) := 2*(2*p-1)^2 / dcCost b₀ K

theorem dcSample_pos (hb : 0 < b₀) (hK : 0 < K) (hp : 1/2 < p) :
    0 < dcSample b₀ K p :=
  div_pos (mul_pos zero_lt_two (pow_pos (by linarith : 0 < 2*p-1) 2)) (dcCost_pos hb hK)

namespace DCWindow
variable (h : DCWindow M b₀ K ε)
include h

theorem separated (i : ι) (hs : 0 < s) (hg : 0 < g) (hG : g ≤ G)
    (hK : dcScale M g < K) :
    2*ε < During.distance G (spike i (h.low_allowed hs)) (spike i (h.high_allowed hs)) :=
  dc_symmetric_separation i hg hG (h.low_allowed hs) (h.high_allowed hs) h.accuracy hK

theorem adaptive {I O : Type} {f : I → O → ℝ} {W : Line → I → ℝ}
    (P : Policy (Physical G d) f r N W) (hf : ∀ j o, f j o ∈ Set.Icc (0:ℝ) 1) (j : I) :
    2 * (W (0,b₀ - K*ε) j - W (0,b₀ + K*ε) j)^2 ≤
      N * access d * (dcCost b₀ K * ε^2) :=
  (signal_test h.low_ne h.high_ne P hf j).trans
    (mul_le_mul_of_nonneg_left h.charge_le (mul_nonneg (Nat.cast_nonneg N) (access_pos d).le))

theorem testing (hs : 0 < s) (hg : 0 < g) (hG : g ≤ G) (hK : dcScale M g < K)
    (hp : 1/2 < p) (hf : Visible.Restricted i M s G d ε p r N) :
    2*(2*p-1)^2 ≤ N * access d * (dcCost b₀ K * ε^2) := by
  obtain ⟨_,P,gap⟩ := hf.compare (fun _ : Unit => ⟨_,h.low_allowed hs⟩)
    (fun _ => ⟨_,h.high_allowed hs⟩) (fun _ => h.separated i hs hg hG hK)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 2*p-1) (gap ()) 2)
    zero_le_two).trans (h.adaptive P (fun _ => Visible.Hit.valid _ _ _ _) ())

theorem restricted (hs : 0 < s) (hg : 0 < g) (hG : g ≤ G) (hK : dcScale M g < K)
    (hp : 1/2 < p) (hf : Visible.Restricted i M s G d ε p r N) :
    dcSample b₀ K p / ε^2 ≤ N * access d := by
  rw [dcSample,div_le_iff₀ (pow_pos h.accuracy 2),div_le_iff₀ (dcCost_pos h.center h.scale)]
  exact (h.testing hs hg hG hK hp hf).trans_eq (by ring)

#print axioms dcSample_pos
#print axioms separated
#print axioms adaptive
#print axioms testing
#print axioms restricted

end DCWindow
end QuantumLearning.Stationary.Info.Direct
