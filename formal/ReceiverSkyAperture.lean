import ReceiverSkyS2Odds
import ReceiverSkyVirgoMass

/-!
# Diameter, inertia and a perfect decision under ideal coherent control
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

/-- Diameter in micrometres. Keep the density and the separation as a
fraction of the diameter fixed. The two preparations use opposite moments. -/
def moment (d : ℝ) :=
  density * (4/3) * π * ((d / 10^6)/2)^3 / 2 * (d / 10^6)^2

def gain (d : ℝ) := (d/1.5)^5

theorem fifth_power (d : ℝ) : moment d = gain d * inertia := by
  rw [moment,gain,inertia,mass,Decision.diameter]
  ring

theorem gain_increases {d D : ℝ} (h : 0 ≤ d) (hl : d ≤ D) :
    gain d ≤ gain D := by
  apply pow_le_pow_left₀ (div_nonneg h (by norm_num))
  exact div_le_div_of_nonneg_right hl (by norm_num) |>.trans_eq rfl

variable {ι : Type} [Fintype ι]

/-- Uniform, error-free classification of the two specified histories.
The operator for each pulse must be an allowed quadrupole. -/
def errorFree (d : ℝ) (e : Tape ι) (N : Submodule ℝ (Tape ι)) : Prop :=
  ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
    ∀ x ∈ N, (tide_reading hu M).law x false = 1 ∧
      (tide_reading hu M).law (x + gain d • e) true = 1

theorem sharp_size (d : ℝ) (hd : 0 ≤ d) (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    errorFree d e N ↔ π/2 ≤ gain d * Metric.infDist e (N : Set _) := by
  have hg : 0 ≤ gain d := by unfold gain; positivity
  rw [← perfect_gain e N hg]
  constructor
  · rintro ⟨u,hu,M,h⟩
    apply (probability _ _ _).mp
    refine ⟨u,hu,M,fun x hx => ?_⟩
    rw [average_success,(h x hx).1,(h x hx).2]
    norm_num
  · intro h
    obtain ⟨u,hu,M,hm⟩ := tidal_success (gain d • e) N
    refine ⟨u,hu,M,fun x hx => ?_⟩
    obtain ⟨a,b⟩ := hm x hx
    have hh := Real.sin_le_one (separation (gain d • e) N)
    unfold odds at h
    exact ⟨by linarith only [a,hh,h],by linarith only [b,hh,h]⟩

/-- A pair of thresholds applies to all smaller or larger preparations,
including the degenerate zero-diameter case. -/
def thresholdBand (e : Tape ι) (N : Submodule ℝ (Tape ι)) (a b : ℝ) :=
  (∀ d, 0 ≤ d → d ≤ a → ¬ errorFree d e N) ∧
  (∀ d, b ≤ d → errorFree d e N)

theorem valid_band {e : Tape ι} {N : Submodule ℝ (Tape ι)} {a b : ℝ} (hb : 0 ≤ b)
    (hu : gain a * Metric.infDist e (N : Set _) < π/2)
    (hl : π/2 ≤ gain b * Metric.infDist e (N : Set _)) :
    thresholdBand e N a b := by
  constructor
  · intro d hd hu'
    rw [sharp_size d hd]
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (gain_increases hd hu') Metric.infDist_nonneg) hu).not_ge
  · intro d hd
    rw [sharp_size d (hb.trans hd)]
    exact hl.trans (mul_le_mul_of_nonneg_right (gain_increases hb hd) Metric.infDist_nonneg)

theorem no_size_for_static (C : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    ¬ errorFree d (skyAction C) constantSky := by
  rw [sharp_size d hd,Metric.infDist_zero_of_mem (sky_member C),mul_zero]
  exact (half_pos Real.pi_pos).not_ge

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.fifth_power
#print axioms QuantumLearning.Receiver.Decision.Sky.gain_increases
#print axioms QuantumLearning.Receiver.Decision.Sky.sharp_size
#print axioms QuantumLearning.Receiver.Decision.Sky.valid_band
#print axioms QuantumLearning.Receiver.Decision.Sky.no_size_for_static
