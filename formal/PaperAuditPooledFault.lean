import PaperAuditPooledAddress

/-!
# A faulty query can even reveal the label of its chosen device
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {n : ℕ} (K : Fin n → ℕ) (i : Fin n)

open _root_.Phase.Metrology

lemma monotone {X Y : Mat Label} (h : X ≤ Y) : insert K i X ≤ insert K i Y := by
  have he : (insert K i (Y-X)).PosSemidef := by
    unfold insert Stream.slot
    apply Stream.tensor_psd
    intro j
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      exact Matrix.le_iff.mp h
    rw [Function.update_of_ne e]
    exact value_psd _
  unfold insert at *
  rwa [Stream.slot_sub,← Matrix.le_iff] at he

lemma before : (0.9898:ℝ) • idle K i ≤ ledger K := by
  have h := monotone K i (charge_bounds flat (K i)).1
  rw [← now K i,idle]
  unfold insert
  rw [← Stream.slot_smul_real]
  exact h

lemma after : ledger (bump K i) ≤ (1.003:ℝ) • idle K i := by
  have ht : value (K i + 1) ≤ (1.003:ℝ) • (1:Mat Label) := by
    have hb := le_trans (charge_bounds flat (K i+1)).2
      (show high (K i+1) • (1:Mat Label) ≤ (1.003:ℝ) • (1:Mat Label) from
        Matrix.le_iff.mpr (by rw [← sub_smul]
                              exact (show (1:Mat Label).PosSemidef from Matrix.PosSemidef.one).smul
                                (sub_nonneg.mpr (stage _).2.2.2)))
    exact hb
  rw [← later K i,idle]
  unfold insert
  rw [← Stream.slot_smul_real]
  exact monotone K i ht

/-- On a corrupted call the circuit may learn the addressed label in full.
All coherences between assignments agreeing there remain unchanged. -/
def Same (i : Fin n) (C X : Mat (Answers n)) : Prop :=
  ∀ x y : Answers n, x i = y i → X x y = C x y

lemma same_value {C X : Mat (Answers n)} (h : Same i C X) :
    rp X (idle K i) = rp C (idle K i) := by
  apply congrArg Complex.re
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply,diag_apply,Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases he : x i = y i
  · rw [h x y he]
  rw [idle,insert_apply,Matrix.one_apply,ite_eq_right (Ne.symm he),mul_zero,mul_zero,mul_zero]

#print axioms before
#print axioms after
#print axioms same_value
end QuantumLearning.GateTetra.Pooled
