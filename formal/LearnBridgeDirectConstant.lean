import LearnBridgeDirectCalibration

/-!
# The zero-frequency witness and its direct Gaussian observation
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info.Direct
open scoped Classical
open Lines Bands Spectrum Wick
open Wick.Readout

variable {ι : Type} [Fintype ι] {M s g G a b : ℝ}

open Operational

theorem dc_gaussian_phase (g : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, Complex.exp (((2*g : ℝ) : ℂ) * x * Complex.I) ∂field v) =
      (dcCoherence g v : ℂ) := by
  rw [← charFun_apply_real,field,charFun_gaussianReal,dcCoherence,Complex.ofReal_exp]
  push_cast
  congr 1
  ring

theorem dc_identity (i : ι) (hg : 0 < g) (hG : g ≤ G) (v : ℝ≥0)
    (h : admissible M s (0,v)) (t : ℝ) :
    ((dcProbe i hg hG).profile false).visibility ((dcProbe i hg hG).profile true)
      (spike i h) (dcProbe i hg hG).strength =
      ∫ x : ℝ, Complex.exp (((2*g : ℝ) : ℂ) * x * Complex.I)
        ∂(seeds.map (fun z => sample (0,v) z t)) := by
  rw [dc_law,dc_visibility,dc_gaussian_phase]

variable {b₀ K p : ℝ}

theorem dc_constant (i : ι) (hb : 0 < b₀) (hm : b₀ < M) (hs : 0 < s)
    (hg : 0 < g) (hG : g ≤ G) (hK : dcScale M g < K) (hp : 1/2 < p) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ h : DCWindow M b₀ K ε,
      Moment (spike i (h.low_allowed hs)) s ∧ Moment (spike i (h.high_allowed hs)) s ∧
      2*ε < During.distance G (spike i (h.low_allowed hs)) (spike i (h.high_allowed hs)) ∧
      ENNReal.ofReal (K^2/(2*M^2)*ε^2) ≤ klDiv (field h.low) (field h.high) ∧
      klDiv (field h.low) (field h.high) ≤ ENNReal.ofReal (dcCost b₀ K * ε^2) ∧
      ∀ r N, (Ideal ι M s G ε p r N → dcSample b₀ K p / ε^2 ≤ N) ∧
        (∀ B, Accurate (noisy ι M s G B) G ε p r N → dcSample b₀ K p / ε^2 ≤ N * B.κ) := by
  filter_upwards [dc_window hb hm ((dcScale_pos M hg).trans hK)] with ε h
  exact ⟨h,(dc_spectrum i (h.low_allowed hs)).2,(dc_spectrum i (h.high_allowed hs)).2,
    h.separated i hs hg hG hK,h.kl.1,h.kl.2,
    fun _ _ => ⟨h.ideal i hs hg hG hK hp,fun _ => h.noisy_bound i hs hg hG hK hp⟩⟩

#print axioms dc_gaussian_phase
#print axioms dc_identity
#print axioms dc_constant

end QuantumLearning.Stationary.Info.Direct
