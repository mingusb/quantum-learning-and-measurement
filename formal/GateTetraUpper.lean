import GateTetraLower

/-!
# Trading the overlap against the success probability
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def success (F : Label → Mat Space) :=
  (∑ g, form (F g) (both g) (both g)) / 4

variable {F : Label → Mat Space} {r t : ℝ}

lemma weight (hp : ∀ g, (F g).PosSemidef) (hr : 0 < r) (ht : 0 < t) (g j : Label) :
    2 * form (F j) unit (both g) ≤
      t * form (F j) unit unit + form (F j) (both g) (both g)/t +
      if j = g then (r-t)*form (F g) unit unit +
        (1/r-1/t)*form (F g) (both g) (both g) else 0 := by
  split
  · subst j
    simp only [div_eq_mul_inv] at *
    have hh := young_div (hp g) unit (both g) r hr
    simp only [div_eq_mul_inv] at hh
    linarith
  rw [add_zero]
  exact young_div (hp j) _ _ t ht

lemma weighted_label (hp : ∀ g, (F g).PosSemidef) (ho : Ordered (∑ j, F j))
    (hr : 0 < r) (ht : 0 < t) (g : Label) :
    2 * form (∑ j, F j) unit (both g) ≤ t + 1/t +
      ((r-t) * form (F g) unit unit + (1/r-1/t) * form (F g) (both g) (both g)) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => weight hp hr ht g j)
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.mul_sum,← Finset.sum_div,← sum_form,ho.reference,ho.normal,mul_one] using hh

theorem weighted (hp : ∀ g, (F g).PosSemidef) (ho : Ordered (∑ j, F j))
    (hr : 0 < r) (ht : 0 < t) :
    8 * b ≤ r + 3*t + (4*success F)/r + (4-4*success F)/t := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => weighted_label hp ho hr ht g)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← sum_form,ho.reference,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  rw [show Fintype.card Label = 4 from rfl] at hh
  push_cast at hh
  unfold success
  simp only [div_eq_mul_inv] at hh ⊢
  linarith [ordered_lower ho]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.weight
#print axioms QuantumLearning.GateTetra.weighted_label
#print axioms QuantumLearning.GateTetra.weighted

