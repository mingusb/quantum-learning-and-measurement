import GateTetraOrder

/-!
# Summing the four constrained overlaps
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {H : Mat Space}

lemma ordered_point (h : Ordered H) (g : Label) :
    2*a * (form H unit (first g) + form H unit (second g)) -
      2*a^2 - 1 ≤ form H unit (both g) := by
  have he := young h.positive unit (first g + second g) (2*a)
  rw [form_add,form_add H (first g + second g),form_symm h.positive (first g + second g) (first g),
    form_symm h.positive (first g + second g) (second g),form_add,form_add,form_symm h.positive (first g) (second g),
    (h.step g).1,(h.step g).2,h.reference,h.cross] at he
  linarith

theorem ordered_lower (h : Ordered H) :
    4 * b ≤ ∑ g, form H unit (both g) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => ordered_point h g)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← form_sum,
    first_mean,second_mean,form_smul,h.reference,Finset.sum_const,
    Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul] at hh
  norm_num at hh
  rw [form_sum] at hh
  unfold b
  linarith

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.ordered_point
#print axioms QuantumLearning.GateTetra.ordered_lower

