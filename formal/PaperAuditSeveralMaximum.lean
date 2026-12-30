import PaperAuditSeveralCeiling

/-!
# No entangled measurement extracts more than the best specialist coordinate
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ} {A : Fin p → Type} [∀ i, Fintype (A i)]
    {H : ∀ i, A i → Mat (entries i)}

lemma toss_estimate (i : Fin p) {a b m : ℝ} (ha : 0 ≤ a+b) (hb : 0 ≤ a-b)
    (v : Params p) (hm : (v i)^2 ≤ m) :
    StopFilter.contribution (StopBridge.line v (toss i a b)) ≤ m * a := by
  have hx : 0 ≤ a := by linarith
  have hn : 0 ≤ m := (sq_nonneg _).trans hm
  rw [toss_value]
  split
  · rw [div_le_iff₀ (by assumption),mul_pow,mul_assoc]
    exact mul_le_mul hm (by nlinarith only [mul_nonneg ha hb]) (sq_nonneg _) hn
  exact mul_nonneg hn hx

theorem greatest (h : Test sensors bitSpace H) (v : Params p) {m : ℝ}
    (hm : ∀ i, (v i)^2 ≤ m) : worth H v ≤ m := by
  have he : ∑ i, ∑ y, bitsLaw H ⟨i,y⟩ 0 = 1 :=
    h.law_total (f := fun _ => source 0) (t := 0) (source_proc 0)
  unfold worth StopFilter.information
  rw [Fintype.sum_sigma,← mul_one m,← he,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  change StopFilter.contribution (StopBridge.line v (bitsLaw H ⟨i,y⟩)) ≤ _
  rw [sensor_law,toss_zero]
  exact toss_estimate i (effect_sign i _ (h.positive i y)).1
    (effect_sign i _ (h.positive i y)).2 v (hm i)

#print axioms toss_estimate
#print axioms greatest
end QuantumLearning.Several.Fisher
