import PaperAuditSeveralMeasure

/-!
# A specialist and a uniform lottery, with their full information functions
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

lemma inspect_worth {w : Params p} (hw : ∀ i, 0 ≤ w i) (v : Params p) :
    worth (inspect w) v = ∑ i, w i * (v i)^2 := by
  unfold worth StopFilter.information
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,observe,inspect_law,toss_value,signBit]
  obtain hi|hi := (hw i).eq_or_lt
  · simp [← hi]
  · simp only [ite_true, Bool.false_eq_true,ite_false, ite_eq_left (show 0 < w i/2 by positivity)]
    field_simp
    ring

lemma inspect_axis {w : Params p} (hw : ∀ i, 0 ≤ w i) (j : Fin p) :
    worth (inspect w) (axis j) = w j := by
  rw [inspect_worth hw,Finset.sum_eq_single j]
  · simp [axis]
  · intro i _ hi
    simp [axis,hi]
  · simp

theorem expert (j : Fin p) :
    Test sensors bitSpace (inspect (axis j)) ∧
      ∀ v, worth (inspect (axis j)) v = (v j)^2 := by
  have h (i : Fin p) : 0 ≤ axis j i := by
    simp only [axis,Pi.single_apply]
    split <;> norm_num
  refine ⟨inspection h (by simp [axis]),?_⟩
  intro v
  rw [inspect_worth h, Finset.sum_eq_single j]
  · simp [axis]
  · intro i _ hi
    simp [axis,hi]
  · simp

theorem balanced (hp : 0 < p) :
    Test sensors bitSpace (inspect (uniform p)) ∧
      ∀ v, worth (inspect (uniform p)) v = (∑ i, (v i)^2)/(p:ℝ) := by
  have h (i : Fin p) : 0 ≤ uniform p i := by unfold uniform; positivity
  refine ⟨inspection h (uniform_total hp),?_⟩
  intro v
  rw [inspect_worth h]
  simp only [uniform,← Finset.mul_sum,div_eq_inv_mul]

#print axioms inspect_worth
#print axioms inspect_axis
#print axioms expert
#print axioms balanced
end QuantumLearning.Several.Fisher
