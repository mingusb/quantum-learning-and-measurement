import WordDistanceRepeat

/-!
# Optimal equal-prior error of a full classical record
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


open Receiver.Decision

def Record.err (d : Record) := (∑ a, min (d.p a) (d.q a)) / 2

def Record.risk (d : Record) (f : d.alphabet → ℝ) :=
  (∑ a, (d.p a * f a + d.q a * (1 - f a))) / 2

def Record.decide (d : Record) (a : d.alphabet) : ℝ :=
  if d.p a ≤ d.q a then 1 else 0

theorem Record.achieves (d : Record) : (∀ i, d.decide i ∈ Icc (0:ℝ) 1) ∧
    d.risk d.decide = d.err := by
  constructor
  · intro i
    unfold decide
    split <;> simp
  · unfold risk err
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold decide
    split
    next h => rw [min_eq_left h]; ring
    next h => rw [min_eq_right (le_of_not_ge h)]; ring

theorem Record.best_rule (d : Record) {f : d.alphabet → ℝ}
    (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) : d.err ≤ d.risk f := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by norm_num)
  intro a _
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (d.p a) (d.q a)) (hf a).1
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (d.p a) (d.q a))
    (sub_nonneg.mpr (hf a).2)
  linarith only [h1,h2]

theorem Record.err_range {d : Record} (hd : d.valid) : d.err ∈ Icc (0:ℝ) (1/2) := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ =>
      le_min (hd.1.1 i) (hd.2.1 i)) (by norm_num)
  · exact div_le_div_of_nonneg_right
      ((Finset.sum_le_sum (fun _ _ => min_le_left _ _)).trans_eq hd.1.2) (by norm_num)

theorem Record.err_le {d : Record} (hd : d.valid) : 2*d.err ≤ 1 - d.h := by
  unfold Record.err Record.h distSq
  rw [sub_sub_cancel,mul_div_cancel₀ _ (by norm_num)]
  apply Finset.sum_le_sum
  intro a _
  have hp := hd.1.1 a
  have hq := hd.2.1 a
  rw [← Real.sqrt_mul hp]
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hp hq) hp

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.Record.achieves
#print axioms QuantumLearning.WordDistance.Record.best_rule
#print axioms QuantumLearning.WordDistance.Record.err_range
#print axioms QuantumLearning.WordDistance.Record.err_le

