import ReceiverSkyTags

/-!
# The local metric of the tagged signal and all fixed instruments
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- The normalization agrees with ordinary Fisher information at positive masses. -/
def Rate (c : ℝ → ℝ → ℝ) (φ I : ℝ) :=
  Tendsto (fun h : ℝ => 4*c (φ+h) φ / h^2) (𝓝[≠] 0) (𝓝 I)

def phaseInfo (φ : ℝ) :=
  4*oddMoment^2 * (fraction*major^2*Real.cos φ^2 + (1-fraction)*minor^2*Real.sin φ^2)

lemma rotation_rate {f : ℝ → ℝ} {φ v : ℝ} (h : HasDerivAt f v φ) :
    Rate (fun x y => separationSq (f x) (f y)) φ (4*v^2) := by
  have a := (hasDerivAt_iff_tendsto_slope_zero.mp h.cos).pow 2
  have b := (hasDerivAt_iff_tendsto_slope_zero.mp h.sin).pow 2
  have c := (a.add b).const_mul (4:ℝ)
  rw [show 4*((-Real.sin (f φ)*v)^2+(Real.cos (f φ)*v)^2) = 4*v^2 by
    linear_combination 4*v^2 * (Real.sin_sq_add_cos_sq (f φ))] at c
  refine c.congr' (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul,separationSq,div_eq_mul_inv,← inv_pow]
  ring

theorem phase_rate (φ : ℝ) : Rate prepared φ (phaseInfo φ) := by
  have a : HasDerivAt first (-(oddMoment*major)*Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul _
  have b : HasDerivAt second (-(oddMoment*minor)* -Real.sin φ) φ :=
    (Real.hasDerivAt_cos φ).const_mul _
  have d := ((rotation_rate a).const_mul fraction).add
    ((rotation_rate b).const_mul (1-fraction))
  rw [show fraction*(4*(-(oddMoment*major)*Real.cos φ)^2) +
      (1-fraction)*(4*(-(oddMoment*minor)* -Real.sin φ)^2) = phaseInfo φ by
    unfold phaseInfo; ring] at d
  refine d.congr' (Eventually.of_forall fun t => ?_)
  simp only [prepared]
  ring

theorem record_rate (φ : ℝ) : Rate (fun x y => roots (observed x) (observed y)) φ (phaseInfo φ) := by
  simp only [observed_chord]
  exact phase_rate _

variable {A H : Type*} [Fintype A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem instrument_bound (M N : Instrument Qubit H A) (φ I : ℝ)
    (h : Rate (fun x y => roots (measured M N x) (measured M N y)) φ I) :
    I ≤ phaseInfo φ := by
  apply le_of_tendsto_of_tendsto' h (record_rate φ)
  intro t
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (optimal_chord M N _ _) (by norm_num)) (sq_nonneg t)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.rotation_rate
#print axioms QuantumLearning.Receiver.Decision.Sky.phase_rate
#print axioms QuantumLearning.Receiver.Decision.Sky.record_rate
#print axioms QuantumLearning.Receiver.Decision.Sky.instrument_bound

