import WordSelectionQueryCount

/-!
# Even one million calls require only fifteen scheduling queries for estimation
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

theorem million : steps 1000000 + 1 = 15 ∧ 32 * (rounds 1000000 + 1) = 416 := by
  have hm : ∀ k : ℕ, 4194304 < k → k ≤ 8388608 → Nat.clog 2 k = 23 := by
    intro k hl hu
    apply Nat.le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by decide)).mpr hu
    · by_contra! h
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
        (show Nat.clog 2 k ≤ 22 by omega)
      exact (not_le.mpr hl) this
  have hh (k b : ℕ) (hl : 2^k < b) (hu : b ≤ 2^(k+1)) : Nat.clog 2 b = k+1 := by
    apply Nat.le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr hu)
    exact Nat.succ_le_of_lt (lt_of_not_ge fun h =>
      (not_le.mpr hl) ((Nat.clog_le_iff_le_pow (by decide)).mp h))
  rw [steps,rounds,hm (2+6*1000000) (by norm_num) (by norm_num),hm (1+6*1000000) (by norm_num) (by norm_num),
    hh 13 (512*23) (by norm_num) (by norm_num),hh 11 (128*23) (by norm_num) (by norm_num)]
  norm_num

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.million

