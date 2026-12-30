import PaperAuditHeraldLaw

/-!
# The weighted bound with an explicit inconclusive outcome
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {F : Label → Mat Space} {R : Mat Space} {r t : ℝ}

lemma Trial.weighted_label (h : Trial F R) (hr : 0 < r) (ht : 0 < t) (g : Label) :
    2 * form (∑ j, F j) unit (both g) ≤
      t * form (∑ j, F j) unit unit + (1 - form R (both g) (both g))/t +
      ((r-t) * form (F g) unit unit + (1/r-1/t) * form (F g) (both g) (both g)) := by
  have hl := h.law g
  rw [← sum_form,← eq_sub_iff_add_eq] at hl
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => weight h.answer hr ht g j)
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.mul_sum,← Finset.sum_div,← sum_form,hl] using hh

lemma Trial.sum_labels (h : Trial F R) (hr : 0 < r) (ht : 0 < t) :
    2 * ∑ g, form (∑ j, F j) unit (both g) ≤
      (r+3*t) * form (∑ j, F j) unit unit +
      (4*success F)/r + (4*errors F R)/t := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => h.weighted_label hr ht g)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_div,← sum_form,Finset.sum_const,Finset.card_univ,
    show Fintype.card Label = 4 from rfl,nsmul_eq_mul] at hh
  push_cast at hh
  unfold errors lost success
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

lemma Trial.sum_skip (h : Trial F R) {u : ℝ} (hu : 0 < u) :
    2 * ∑ g, form R unit (both g) ≤ 4*u * form R unit unit + (4*lost R)/u := by
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun g _ => young_div h.skip unit (both g) u hu)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_const,Finset.card_univ,show Fintype.card Label = 4 from rfl,nsmul_eq_mul] at hh
  push_cast at hh
  unfold lost
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem Trial.cost (h : Trial F R) (hr : 0 < r) (ht : 0 < t)
    (hw : r+3*t = 4*b) :
    4*b ≤ (4*success F)/r + (4*errors F R)/t + (4*lost R)/b := by
  have hb : 0 < b := by norm_num [b,a]
  have hi := h.sum_labels hr ht
  rw [hw] at hi
  have ho := ordered_lower h.ordered
  simp only [add,Finset.sum_add_distrib] at ho
  have hc := h.ordered.reference
  rw [add] at hc
  linarith only [hi,h.sum_skip hb,ho,congrArg (fun x => 4*b*x) hc]

#print axioms Trial.sum_labels
#print axioms Trial.sum_skip
#print axioms Trial.cost
end QuantumLearning.GateTetra.Herald
