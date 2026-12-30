import PaperAuditPooledFault

/-!
# Tracing out the query wire leaves the Gram matrix on hidden lists
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open _root_.Phase.Metrology
variable {G : Type} [Fintype G] [DecidableEq G]

lemma rp_order {Y : Type} [Fintype Y] {A X Z : Mat Y}
    (ha : A.PosSemidef) (h : X ≤ Z) : rp A X ≤ rp A Z := by
  have he := rp_nonneg ha (Matrix.le_iff.mp h)
  rwa [rp_sub,sub_nonneg] at he

def reduce (B : Mat (G × D)) : Mat G := Matrix.of fun x y =>
  ∑ i : D, B (x,i) (y,i)

omit [DecidableEq G] [Fintype G] in
lemma reduction {B : Mat (G × D)} (hb : B.PosSemidef) : (reduce B).PosSemidef := by
  have h (j : D) := hb.submatrix (fun x : G => (x,j))
  have he : reduce B = ∑ i : D, B.submatrix (fun x : G => (x,i)) (fun x : G => (x,i)) := by
    ext x y
    simp [reduce,Matrix.sum_apply]
  rw [he,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

omit [DecidableEq G] in
lemma pairing (B : Mat (G × D)) (M : Mat G) :
    rp (reduce B) M = rp B (carryWire M) := by
  apply congrArg Complex.re
  rw [Matrix.trace,Matrix.trace,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  simp only [reduce,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [carryWire]
  intro k _ hk
  simp [carryWire,hk]

def delivered (g : G → Label) (B : Mat (G × D)) :=
  reduce (select g * B * (select g)ᴴ)

lemma unchanged (g : G → Label) (B : Mat (G × D)) (M : Mat G) :
    rp (delivered g B) M = rp B ((select g)ᴴ * carryWire M * select g) := by
  rw [delivered,pairing,rp,rp,Matrix.mul_assoc (select g * B),Matrix.trace_mul_comm (select g * B),
    ← Matrix.mul_assoc,Matrix.trace_mul_comm _ B]

#print axioms rp_order
#print axioms reduction
#print axioms pairing
#print axioms unchanged
end QuantumLearning.GateTetra.Pooled
