import ReceiverDecisionCircleReversal

/-!
# The two phase settings for the experiment without an orbital clock
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

def flip {u : ℂ} (hu : ‖u‖ ≤ 1) := tide_reading (allowed_orientations hu) dark

theorem flip_dark {u : ℂ} (hu : ‖u‖ ≤ 1) {x : Tape Times} (hx : x ∈ constantSky) :
    (flip hu).law x true = 0 := by
  rw [flip,dark_reading,cancels u hx,Real.sin_zero]
  norm_num

theorem flip_power {u : ℂ} (hu : ‖u‖ ≤ 1) {x : Tape Times} (hx : x ∈ constantSky) (a : ℝ) :
    (flip hu).law (x+circular a) true =
      Real.sin (oddMoment * quadrupole u (oscillation a))^2 := by
  rw [flip,dark_reading,paired_phase _ hx]

theorem diagonals : ∃ u : ℂ, ‖u‖ = 1 ∧ u^2 = Complex.I := by
  obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (show 0 < 2 by decide)
  refine ⟨u,(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_,h⟩
  rw [← norm_pow,h,Complex.norm_I,one_pow]

def power (r c : ℝ) := Real.sin (oddMoment*r*c)^2

theorem major_power {x : Tape Times} (hx : x ∈ constantSky) (a : ℝ) :
    (flip (norm_one (α:=ℂ)).le).law (x+circular a) true = power major (Real.sin a) := by
  rw [flip_power _ hx]
  simp only [power,quadrupole,projection_cartesian,oscillation,one_pow,Complex.one_re,
    Complex.one_im,one_mul,zero_mul,neg_zero,add_zero,neg_mul,mul_neg,Real.sin_neg,neg_sq,mul_assoc]

theorem minor_power {u : ℂ} (hu : ‖u‖ ≤ 1) (he : u^2 = Complex.I)
    {x : Tape Times} (hx : x ∈ constantSky) (a : ℝ) :
    (flip hu).law (x+circular a) true = power minor (Real.cos a) := by
  rw [flip_power _ hx]
  simp only [power,quadrupole,projection_cartesian,oscillation,he,Complex.I_re,
    Complex.I_im,one_mul,zero_mul,neg_zero,zero_add,neg_mul,mul_neg,Real.sin_neg,neg_sq,mul_assoc]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.flip_dark
#print axioms QuantumLearning.Receiver.Decision.flip_power
#print axioms QuantumLearning.Receiver.Decision.diagonals
#print axioms QuantumLearning.Receiver.Decision.major_power
#print axioms QuantumLearning.Receiver.Decision.minor_power

