import PaperAuditHeraldOrthogonal
import PaperAuditHeraldOptimum
import GateTetraSeparation

/-!
# Two unrestricted calls and exactly three sequential calls
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- Include the unused subspace in the first answer. The measurement
has four outcomes and no heralding flag. -/
def report (j : Label) : Mat Port :=
  states * P j * statesᴴ + if j = 0 then 1 - states * statesᴴ else 0

theorem report_valid : (∀ j, (report j).PosSemidef) ∧ ∑ j, report j = 1 := by
  constructor
  · intro j
    refine ((valid_P j).mul_mul_conjTranspose_same states).add ?_
    split
    · apply transfer
      rw [distinguish,sub_self]
      exact PosSemidef.zero
    exact PosSemidef.zero
  simp only [report,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,
    add_P,Matrix.mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  abel

lemma unused : (1 - states * statesᴴ) * states = 0 := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,distinguish,Matrix.mul_one,sub_self]

lemma sandwich (j : Label) : statesᴴ * report j * states = P j := by
  have he : (if j = 0 then (1:Mat Port) - states * statesᴴ else 0) * states = 0 := by
    split
    · exact unused
    rw [Matrix.zero_mul]
  rw [Matrix.mul_assoc,report,Matrix.add_mul,he,add_zero,Matrix.mul_assoc,distinguish,
    Matrix.mul_one,← Matrix.mul_assoc,distinguish,Matrix.one_mul]

theorem noiseless (g k : Label) :
    (star (experiment k) ⬝ᵥ report g *ᵥ experiment k) = if g = k then 1 else 0 := by
  change (statesᴴ * (report g * states)) k k = _
  rw [← Matrix.mul_assoc,sandwich,P,diagonal_apply_eq]
  by_cases h : g = k
  · subst k; rfl
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

/-- The positive tester and the ordinary circuit are compared on exactly
the same four channels. Every two-call ordered probability is bounded,
including circuits padded with a discarded call. -/
theorem two_or_three :
    (∃ H : Label → Mat (Slots 2 D), JointTester H ∧
      ∀ g k, (H g * copies 2 (choiOp (gate k))).trace = if g = k then 1 else 0) ∧
    (∀ p ∈ allowed, p < 1) ∧
    (bellᴴ * bell).trace = 1 ∧ (∀ g, (oracle g)ᴴ * oracle g = 1) ∧ mixᴴ * mix = 1 ∧
    (∀ j, (report j).PosSemidef) ∧ (∑ j, report j) = 1 ∧
    (∀ j k, star (experiment k) ⬝ᵥ report j *ᵥ experiment k = if j = k then 1 else 0) := by
  refine ⟨separation.2.1,?_,bell_norm,valid_oracle,mixer,report_valid.1,report_valid.2,noiseless⟩
  intro p hp
  exact (sharp.2 hp).trans_lt (by linarith [error_bounds.1])

#print axioms report_valid
#print axioms noiseless
#print axioms two_or_three
end QuantumLearning.GateTetra.Herald
