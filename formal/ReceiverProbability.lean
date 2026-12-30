import ReceiverCompose
import GuardedPhaseLaw

/-!
# From a positive operator valued measure to a finite outcome law
-/

noncomputable section
namespace QuantumLearning.Receiver

open Matrix _root_.Phase _root_.Phase.Metrology GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

variable {Ω : Type} [Fintype Ω] {E : Ω → Mat Q} {F : Mat Q}

theorem state_sum (he : ∑ y, E y = 1) (z : ℂ) :
    ∑ y, rp (E y) (state z) = 1 := by
  rw [← state_one z,rp_comm 1,← he,Stream.rp_finset_sum]
  exact Finset.sum_congr rfl fun _ _ => rp_comm _ _

theorem tangent_sum (he : ∑ y, E y = 1) (u : ℂ) :
    ∑ y, rp (E y) (differential u) = 0 := by
  have h : rp 1 (differential u) = 0 := by
    rw [state_velocity (Matrix.isHermitian_one)]
    simp
  rw [← h,rp_comm 1,← he,Stream.rp_finset_sum]
  exact Finset.sum_congr rfl fun _ _ => rp_comm _ _

theorem control_mass {z u : ℂ} {L q : ℝ}
    (hz : ‖z‖ ≤ 1) (hc : Controls z u L) (h : F.PosSemidef) (hq : L^2 ≤ q) :
    rp F (differential u)^2 ≤ rp F (state z) * (q * rp F (state (-z))) := by
  have h1 := rp_nonneg h (state_psd hz)
  have h2 := rp_nonneg h (state_psd (show ‖-z‖ ≤ 1 by rwa [norm_neg]))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq h2) h1)
  rw [state_velocity h.isHermitian,state_affine h.isHermitian,
    state_affine h.isHermitian,mul_neg,Complex.neg_re,mul_left_comm]
  refine (hc _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (offset_ge h) 2]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v d : ι → ℝ} {Z : ι → Mat Wire}

theorem controls_law {q L : ℝ} (hv : ∀ i, Valid (v i)) (hZ : ∀ i, cross channelSpace (Z i))
    (he : ∀ y, (E y).PosSemidef) (hs : ∑ y, E y = 1)
    (hc : Controls (coherence v Z) (GuardedPhase.slope v d Z) L) (hq : L^2 ≤ q) :
    LawControl q (fun y => finalLaw v d Z (E y)) := by
  have hz := coherence_le hv hZ
  refine ⟨(sq_nonneg _).trans hq,fun y => ?_,?_,
      fun y => rp (E y) (differential (GuardedPhase.slope v d Z)),
      fun y => rp (E y) (state (-coherence v Z)),
      fun y => finalLaw_derivative v d Z (he y).isHermitian,tangent_sum hs _,
      fun y => rp_nonneg (he y) (state_psd (by rwa [norm_neg])),state_sum hs _,fun y => ?_⟩
  · simp only [finalLaw_zero]
    exact rp_nonneg (he y) (state_psd hz)
  · simp only [finalLaw_zero]
    exact state_sum hs _
  · simp only [finalLaw_zero]
    exact control_mass hz hc (he y) hq

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.state_sum
#print axioms QuantumLearning.Receiver.tangent_sum
#print axioms QuantumLearning.Receiver.control_mass
#print axioms QuantumLearning.Receiver.controls_law

