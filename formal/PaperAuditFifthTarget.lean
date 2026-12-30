import PaperAuditFifthProgram

/-!
# Recovering the target from the single-word score
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

/-- The largest admissible target can be read from the returned score.
It requires no optimizer over global tests. -/
def target (q : ℝ) : ℝ := sSup {t | t ∈ Set.Icc (0:ℝ) 1 ∧ price t ≤ q}

theorem target_max {q : ℝ} (hq : 0 ≤ q) :
    IsGreatest {t | t ∈ Set.Icc (0:ℝ) 1 ∧ price t ≤ q} (target q) := by
  have hc : Continuous price := by unfold price; fun_prop
  have he : IsCompact {t | t ∈ Set.Icc (0:ℝ) 1 ∧ price t ≤ q} :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  apply he.isGreatest_sSup
  exact ⟨0,⟨le_rfl,zero_le_one⟩,by simpa [price] using hq⟩

theorem increasing {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ 1) :
    price t < price u := by
  have hu' := ht.trans htu.le
  have he : 0 < 18 - u^2 - u*t - t^2 := by
    linarith [pow_le_one₀ hu' hu (n:=2), pow_le_one₀ ht (htu.le.trans hu) (n:=2),
      (mul_le_of_le_one_left ht hu).trans (htu.le.trans hu)]
  unfold price
  linarith only [mul_pos (sub_pos.mpr htu) he]

#print axioms target_max
#print axioms increasing
end QuantumLearning.Fifth
