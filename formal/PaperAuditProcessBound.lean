import PaperAuditProcessCompletion

/-!
# A process dominating every permitted payoff
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

/-- Any upper bound on guessing probability has a deterministic witness. -/
theorem dual [Nonempty D] [Nonempty L] (hv : traceless V) {A : L → Mat D} {c : ℝ}
    (ha : ∀ i, (A i).PosSemidef) (hc : c ∈ upperBounds (values V A)) (hc' : 0 < c) :
    ∃ Y, proc V Y ∧ ∀ i, (c • Y - A i).PosSemidef := by
  classical
  obtain ⟨B,hb,he,ht⟩ := completion hv ha hc
  refine ⟨c⁻¹ • B, GateTetra.deterministic_of_tests hv
    (hb.smul (inv_pos.mpr hc').le) ?_, ?_⟩
  · intro T hT
    rw [rp_comm, rp_smul, rp_comm, ht T hT, inv_mul_cancel₀ hc'.ne']
  · intro i
    rw [smul_smul, mul_inv_cancel₀ hc'.ne', one_smul]
    exact he i

/-- With traceless perturbations the uniformly mixed effect is a tester. -/
theorem reference [Nonempty D] (hv : traceless V) :
    tester V ((Fintype.card D : ℝ)⁻¹ • 1) := by
  have h : 0 < (Fintype.card D : ℝ) := by positivity
  apply (tester_iff (PosSemidef.one.smul (inv_pos.mpr h).le)).mpr
  intro P hp
  rw [rp_smul, rp_one, proc.trace_re hv hp, inv_mul_cancel₀ h.ne']

#print axioms dual
#print axioms reference
end QuantumLearning.ProcessReading
