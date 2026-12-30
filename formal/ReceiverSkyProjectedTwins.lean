import ReceiverSkyDiskObjects

/-!
# Thresholds for three specified projected contrasts and one unseen solar mass
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def transitionBand (A B : ℂ) (l u : ℝ) :=
  (∀ d : ℝ, 0 < d → d ≤ l → ∃ t, t ∈ withBody A 1 d ∧ t ∈ withBody B 1 d) ∧
  (∀ d : ℝ, u ≤ d → ¬ ∃ t, t ∈ withBody A 1 d ∧ t ∈ withBody B 1 d)

theorem band_of_bounds (A B : ℂ) {l u : ℝ} (hu : 0 < u)
    (hl : ‖B-A‖ * l^3 ≤ 3*gmSun) (hr : 3*gmSun < ‖B-A‖ * u^3) :
    transitionBand A B l u := by
  constructor
  · intro d hd h
    rw [body_indistinct _ _ (by norm_num) hd,mul_one]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h 3) (norm_nonneg _)) hl
  · intro d h
    rw [body_indistinct _ _ (by norm_num) (hu.trans_le h),mul_one,not_le]
    exact hr.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h 3) (norm_nonneg _))

theorem band_of_parsecs (A B : ℂ) {l u q r : ℝ} (hl : 0 < l) (hu : 0 < u)
    (h₁ : q ≤ ‖B-A‖) (h₂ : ‖B-A‖ ≤ r)
    (h₃ : r * (l*30856775814913674)^3 ≤ 3*gmSun)
    (h₄ : 3*gmSun < q * (u*30856775814913672)^3) :
    transitionBand A B (l*metrePC) (u*metrePC) := by
  have hp : 0 < metrePC := lt_trans (by norm_num) parsec_interval.1
  apply band_of_bounds A B (by positivity)
  · refine le_trans ?_ h₃
    exact mul_le_mul h₂ (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left parsec_interval.2.le hl.le) _) (by positivity)
      ((norm_nonneg _).trans h₂)
  · exact h₄.trans_le (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left parsec_interval.1.le hu.le) _) (by positivity) (norm_nonneg _))

/-- Projected contrasts enter as intervals, independently of favorable orientations. -/
theorem projected_virgo (A B : ℂ) (h₁ : 9.46550/10^37 ≤ ‖B-A‖)
    (h₂ : ‖B-A‖ ≤ 9.46551/10^37) :
    transitionBand A B (242.81*metrePC) (242.82*metrePC) := by
  apply band_of_parsecs A B (by norm_num) (by norm_num) h₁ h₂ <;> norm_num [gmSun]

theorem projected_andromeda (A B : ℂ) (h₁ : 1.681010/10^35 ≤ ‖B-A‖)
    (h₂ : ‖B-A‖ ≤ 1.681011/10^35) :
    transitionBand A B (93.06*metrePC) (93.07*metrePC) := by
  apply band_of_parsecs A B (by norm_num) (by norm_num) h₁ h₂ <;> norm_num [gmSun]

theorem projected_s_two (A B : ℂ) (h₁ : 4.681994/10^20 ≤ ‖B-A‖)
    (h₂ : ‖B-A‖ ≤ 4.681995/10^20) :
    transitionBand A B (136.44*metreAU) (136.45*metreAU) := by
  apply band_of_bounds A B (by norm_num [metreAU])
  · refine (mul_le_mul_of_nonneg_right h₂ (by norm_num [metreAU] : 0 ≤ (136.44*metreAU)^3)).trans ?_
    norm_num [metreAU,gmSun]
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h₁
      (by norm_num [metreAU] : 0 ≤ (136.45*metreAU)^3))
    norm_num [metreAU,gmSun]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.band_of_bounds
#print axioms QuantumLearning.Receiver.Decision.Sky.band_of_parsecs
#print axioms QuantumLearning.Receiver.Decision.Sky.projected_virgo
#print axioms QuantumLearning.Receiver.Decision.Sky.projected_andromeda
#print axioms QuantumLearning.Receiver.Decision.Sky.projected_s_two
