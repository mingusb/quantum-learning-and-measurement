import PaperAuditSeveralUniversal

/-!
# One available measurement of a coordinate carried by a binary state
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

def toss (i : Fin p) (a b : ℝ) (v : Params p) : ℝ := a + Real.sin (v i) * b

lemma toss_zero (i : Fin p) (a b : ℝ) : toss i a b 0 = a := by simp [toss]

lemma toss_line (i : Fin p) (a b : ℝ) (v : Params p) :
    HasDerivAt (StopBridge.line v (toss i a b)) (v i * b) 0 := by
  have ht := ((((hasDerivAt_id' (0:ℝ)).mul_const (v i)).sin).mul_const b).const_add a
  simp only [zero_mul,Real.cos_zero,one_mul] at ht
  exact ht

lemma toss_value (i : Fin p) (a b : ℝ) (v : Params p) :
    StopFilter.contribution (StopBridge.line v (toss i a b)) =
      if 0 < a then (v i * b)^2/a else 0 := by
  have hn : StopBridge.line v (toss i a b) 0 = a := by rw [StopBridge.line,zero_smul,toss_zero]
  rw [StopFilter.contribution,hn,(toss_line i a b v).deriv]

lemma toss_axes (i : Fin p) {a b : ℝ} (ha : 0 ≤ a+b) (hb : 0 ≤ a-b) :
    ∑ j, StopFilter.contribution (StopBridge.line (axis j) (toss i a b)) ≤ a := by
  rw [Finset.sum_eq_single i]
  · rw [toss_value,show axis i i = 1 by simp [axis],one_mul]
    split
    · exact (div_le_iff₀ (by assumption)).mpr (by nlinarith only [mul_nonneg ha hb])
    · linarith only [ha,hb]
  · intro j _ hj
    simp [toss_value,axis,Ne.symm hj]
  · simp

#print axioms toss_zero
#print axioms toss_line
#print axioms toss_value
#print axioms toss_axes
end QuantumLearning.Several.Fisher
