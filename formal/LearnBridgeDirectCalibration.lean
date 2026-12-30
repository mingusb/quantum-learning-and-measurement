import LearnBridgeDirectTesting
import LearnBridgeIdealMinimax

/-!
# The direct observation obstruction for the full operational calibration problem
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info.Direct
open scoped Classical
open Lines Bands Spectrum Wick
open Wick.Readout

variable {ι : Type} [Fintype ι] {M s g G a b : ℝ}

open Operational Calibration
variable {b₀ K ε p : ℝ} {r N : ℕ} {B : BinaryDevice}

namespace DCWindow
variable (h : DCWindow M b₀ K ε)
include h

theorem ideal (i : ι) (hs : 0 < s) (hg : 0 < g) (hG : g ≤ G)
    (hK : dcScale M g < K) (hp : 1/2 < p) (hf : Ideal ι M s G ε p r N) :
    dcSample b₀ K p / ε^2 ≤ N := by
  have hc : Continuous (fun q : ℝ => dcSample b₀ K q / ε^2) := by
    unfold dcSample
    fun_prop
  refine le_of_tendsto (hc.continuousWithinAt (s := Set.Iio p) (x := p)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hp)] with q hq hq'
  simpa only [access,mul_one] using h.restricted hs hg hG hK hq' (hf.restrict i hq)

theorem noisy_bound (i : ι) (hs : 0 < s) (hg : 0 < g) (hG : g ≤ G)
    (hK : dcScale M g < K) (hp : 1/2 < p)
    (hf : Accurate (noisy ι M s G B) G ε p r N) :
    dcSample b₀ K p / ε^2 ≤ N * B.κ :=
  h.restricted hs hg hG hK hp (hf.restrict i)

end DCWindow

theorem dc_rate (i : ι) (hb : 0 < b₀) (hm : b₀ < M) (hs : 0 < s)
    (hg : 0 < g) (hG : g ≤ G) (hK : dcScale M g < K) (hp : 1/2 < p) :
    0 < dcSample b₀ K p ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ r N,
      (Ideal ι M s G ε p r N → dcSample b₀ K p / ε^2 ≤ N) ∧
      (∀ B, Accurate (noisy ι M s G B) G ε p r N → dcSample b₀ K p / ε^2 ≤ N * B.κ) := by
  have hk := (dcScale_pos M hg).trans hK
  refine ⟨dcSample_pos hb hk hp,?_⟩
  filter_upwards [dc_window hb hm hk] with ε h r N
  exact ⟨h.ideal i hs hg hG hK hp,fun _ => h.noisy_bound i hs hg hG hK hp⟩

theorem dc_lower_bound (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1/2 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ r N,
      (Ideal ι M s G ε p r N → c / ε^2 ≤ N) ∧
      (∀ B, Accurate (noisy ι M s G B) G ε p r N → c / ε^2 ≤ N * B.κ) :=
  ⟨_,dc_rate (Classical.arbitrary ι) (half_pos hm) (half_lt_self hm) hs hg le_rfl
    (lt_add_one (dcScale M G)) hp⟩

#print axioms DCWindow.ideal
#print axioms DCWindow.noisy_bound
#print axioms dc_rate
#print axioms dc_lower_bound

end QuantumLearning.Stationary.Info.Direct
