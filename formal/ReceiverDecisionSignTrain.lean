import ReceiverDecisionSignOffset

/-!
# The pair of configurations implements an affine, common-control protocol
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pulse_affine (a : E → ℝ) (r : E →ₗ[ℝ] ℝ) : AffineDrive (pulse a r) := by
  constructor
  · intro x h t v
    apply qubit_ext <;> simp only [pulse,gen_apply,map_add,map_sub,
      PiLp.add_apply,ket_zero,ket_one,Complex.ofReal_add,Complex.ofReal_sub] <;> ring
  · intro t x h u v
    change |r (x+u • h) - r (x+v • h)| = |u-v| * |r (x+h) - r x|
    rw [map_add,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      add_sub_cancel_left,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
  · exact fun _ _ _ _ => abs_nonneg _

theorem affine_pulse {a : E → ℝ} {c : E → E → ℝ}
    (h : AffineRun E Qubit (fun x => rotated (a x)) c) (r : E →ₗ[ℝ] ℝ) :
    AffineRun E Qubit (fun x => rotated (a x + r x)) (fun x y => c x y + |r x-r y|) := by
  have h0 : AffineRun E Qubit (fun x => (pulse a r).state x 0) c := by simpa [pulse] using h
  simpa [pulse,cost,intervalIntegral.integral_const] using
    AffineRun.expose (pulse a r) (pulse_affine a r) h0

theorem affine_train {ι : Type*} (r : ι → E →ₗ[ℝ] ℝ) (s : Finset ι) :
    AffineRun E Qubit (fun x => rotated (∑ i ∈ s, r i x))
      (fun x y => ∑ i ∈ s, |r i x-r i y|) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply AffineRun.start
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [qubit_norm,rotated,ket_zero,ket_one]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj,add_comm (r j _),add_comm |r j _-r j _|]
    exact affine_pulse ih (r j)

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.pulse_affine
#print axioms QuantumLearning.Receiver.Decision.affine_pulse
#print axioms QuantumLearning.Receiver.Decision.affine_train

