import PaperAuditPooledRead

/-!
# Charged Gram matrices for a call on a chosen wire
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

def select (g : G → Label) : Mat (G × D) :=
  Matrix.of fun i j => if i.1 = j.1 then gate (g i.1) i.2 j.2 else 0

def carryWire (M : Mat G) := M ⊗ₖ (1:Mat D)

lemma propagate (M : Mat G) (g : G → Label) (x y : G) (i j : D) :
    (carryWire M * select g) (x,i) (y,j) = M x y * gate (g y) i j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · simp [carryWire,select,Matrix.one_apply]
  intro m _ hm
  simp [select,hm]

lemma pull_entry (M : Mat G) (g : G → Label) (x y : G) (i j : D) :
    ((select g)ᴴ * carryWire M * select g) (x,i) (y,j) =
      M x y * ((gate (g x))ᴴ * gate (g y)) i j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply,propagate,conjTranspose_apply]
    simp only [select,of_apply,ite_true]
    ring
  intro m _ hm
  simp [select,hm]

lemma isometry (g : G → Label) : (select g)ᴴ * select g = 1 := by
  have he : carryWire (1:Mat G) = 1 := one_kronecker_one
  ext ⟨x,i⟩ ⟨y,j⟩
  have hx := pull_entry 1 g x y i j
  rw [he,Matrix.mul_one] at hx
  rw [hx]
  by_cases h : x = y
  · subst y; simp [gate_valid,Matrix.one_apply]
  simp [h]

#print axioms propagate
#print axioms pull_entry
#print axioms isometry
end QuantumLearning.GateTetra.Pooled
