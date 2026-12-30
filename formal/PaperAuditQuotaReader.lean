import PaperAuditQuotaCircuit
import PaperAuditMReaderBinomial

/-!
# What can the rest of the list buy?
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

open Set Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker
open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra QuantumLearning.Reset.Ports

variable {n m : ℕ}

open QuantumLearning.PaperAudit.Rotations

/-- The same two-qutrit circuit is within a factor depending only on
the permitted errors, for every list length and every quota at once. -/
theorem all_quotas (n : ℕ) :
    runLab (readerRecord n) ∧
    ∀ (p : Report n), runLab p → ∀ m : ℕ,
      boxRate p ideal ideal m ≤
        Real.sqrt (12*m+1) * boxRate (readerRecord n) ideal ideal m := by
  refine ⟨read_list n,?_⟩
  intro p hp m
  obtain ⟨k,hk,hu,h⟩ := recorded_upper hp m
  exact h.trans (mul_le_mul_of_nonneg_left (reader_binomial hk hu) (Real.sqrt_nonneg _))

theorem hundred_errors {p : Report n} (hp : runLab p) :
    boxRate p ideal ideal 100 ≤ 35 * boxRate (readerRecord n) ideal ideal 100 := by
  have hb : 0 ≤ boxRate (readerRecord n) ideal ideal 100 := by
    apply le_trans _ (reader_binomial (Nat.zero_le n) (Nat.zero_le 100))
    simpa using pow_nonneg optimum_pos.le n
  refine ((all_quotas n).2 p hp 100).trans (mul_le_mul_of_nonneg_right ?_ hb)
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)

theorem no_errors {p : Report n} (hp : runLab p) :
    boxRate p ideal ideal 0 ≤ boxRate (readerRecord n) ideal ideal 0 := by
  simpa using (all_quotas n).2 p hp 0

#print axioms all_quotas
#print axioms hundred_errors
#print axioms no_errors
end QuantumLearning.PaperAudit.Quota
