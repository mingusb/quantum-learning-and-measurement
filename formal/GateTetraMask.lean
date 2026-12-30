import GateTetraFactor

/-!
# Separation of the four parity sectors
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
def serial (x : Space) : Fin 81 :=
  ⟨x.1.2.val * 27 + x.1.1.val * 9 + x.2.2.val * 3 + x.2.1.val, by omega⟩

def color (x : Space) : Label := ![0,3,2,3,0,1,2,1,0,3,0,1,0,3,2,1,2,3,2,1,0,1,2,3,0,3,2,3,0,1,0,3,2,1,2,3,0,3,2,3,0,1,2,1,0,1,2,3,2,1,0,3,0,1,2,1,0,1,2,3,0,3,2,1,2,3,2,1,0,3,0,1,0,3,2,3,0,1,2,1,0] (serial x)

def addr0 (x : Space) : Fin 21 := ![0,0,0,0,1,0,0,0,2,0,3,0,4,0,0,0,0,0,0,0,5,0,0,0,6,0,0,0,7,0,8,0,0,0,0,0,9,0,0,0,10,0,0,0,11,0,0,0,0,0,12,0,13,0,0,0,14,0,0,0,15,0,0,0,0,0,0,0,16,0,17,0,18,0,0,0,19,0,0,0,20] (serial x)
def addr1 (x : Space) : Fin 20 := ![0,8,19,9,0,0,18,1,0,11,0,2,0,12,13,3,14,10,17,4,0,5,15,7,0,6,16,16,0,6,0,17,4,7,5,15,0,18,1,19,0,8,0,9,0,10,3,14,2,11,0,13,0,12,12,13,0,14,10,3,0,2,11,15,7,5,6,16,0,4,0,17,0,0,9,1,0,18,8,19,0] (serial x)

def masked {n : Type} (A : Matrix n n ℤ) (f : Space → n)
    (use : Label → Prop) [DecidablePred use] (i j : Space) : ℤ :=
  if color i = color j ∧ use (color i) then A (f i) (f j) else 0

theorem mask_pos {n : Type} {A : Matrix n n ℤ} (h : (ofInt A).PosSemidef)
    (f : Space → n) (use : Label → Prop) [DecidablePred use] :
    (ofInt (masked A f use)).PosSemidef := by
  let M : Mat Label := diagonal (fun k => if use k then 1 else 0)
  have hm : M.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i; split <;> norm_num
  let e (i : Space) := (color i,f i)
  have ht : ofInt (masked A f use) = (M ⊗ₖ ofInt A).submatrix e e := by
    ext i j
    by_cases h₁ : color i = color j
    · by_cases h₂ : use (color j) <;> simp [ofInt,masked,e,M,h₁,h₂]
    simp [ofInt,masked,e,M,h₁]
  rw [ht]
  exact (hm.kronecker h).submatrix e

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.mask_pos

