import OrderAverage

/-!
# Symmetries of the averaged total, with or without the last slot prescribed
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {F : CM}

theorem mirror_symm (F : CM) : Reflects (mirror F) := by
  intro i j
  simp only [mirror,reflect,Matrix.smul_apply,Matrix.add_apply,Matrix.submatrix_apply,
    Matrix.transpose_apply,rev2]
  rw [add_comm]

theorem flip_turn (i : Ix) : flipBits (turn i) = turn (flipBits i) :=
  (bits i).2.2.2.2.2.2.2.2.2.1

theorem flip_swap (i : Ix) : flipBits (firstTwo i) = firstTwo (flipBits i) :=
  (bits i).2.2.2.2.2.2.2.2.2.2

theorem joint_reflects (F : CM) : Reflects (jointAvg F) := by
  intro i j
  simp only [jointAvg,orbit,rotate,Matrix.smul_apply,Matrix.add_apply,Matrix.submatrix_apply]
  rw [mirror_symm F i j,mirror_symm F (turn i) (turn j),
    mirror_symm F (turn (turn i)) (turn (turn j))]
  simp only [flip_turn]

theorem joint_cyclic (F : CM) : Cyclic (jointAvg F) := by
  intro i j
  simp only [jointAvg,orbit,rotate,Matrix.smul_apply,Matrix.add_apply,Matrix.submatrix_apply,
    turn3]
  rw [add_assoc, add_comm (mirror F i j)]

theorem last_reflects (F : CM) : Reflects (lastAvg F) := by
  intro i j
  simp only [lastAvg,exchange,Matrix.smul_apply,Matrix.add_apply,Matrix.submatrix_apply]
  rw [mirror_symm F i j,mirror_symm F (firstTwo i) (firstTwo j)]
  simp only [flip_swap]

theorem last_exchanged (F : CM) : Exchanged (lastAvg F) := by
  intro i j
  simp only [lastAvg,exchange,Matrix.smul_apply,Matrix.add_apply,Matrix.submatrix_apply,sw2]
  rw [add_comm]

theorem last_preserved (h : Last F) : Last (lastAvg F) := by
  have aux (i j : Ix) (ne : low i ≠ low j) : mirror F i j = 0 := by
    have nn : low (flipBits j) ≠ low (flipBits i) := by
      obtain ⟨_,_,_,_,_,_,_,_,a,_⟩ := bits i
      obtain ⟨_,_,_,_,_,_,_,_,b,_⟩ := bits j
      rw [a,b]
      exact (Fin.rev_injective.ne ne.symm)
    simp [mirror,reflect,h i j ne,h _ _ nn]
  intro i j ne
  have en : low (firstTwo i) ≠ low (firstTwo j) := by
    rw [(bits i).2.2.2.2.2.1,(bits j).2.2.2.2.2.1]
    exact ne
  simp [lastAvg,exchange,aux i j ne,aux _ _ en]

theorem diagonal_preserved (h : Diag F) : Diag (jointAvg F) := by
  have aux (i j : Ix) (ne : i ≠ j) : mirror F i j = 0 := by
    have nn : flipBits j ≠ flipBits i := oppositeIx.injective.ne ne.symm
    simp [mirror,reflect,h i j ne,h _ _ nn]
  intro i j ne
  have n₁ : turn i ≠ turn j := cycleIx.injective.ne ne
  have n₂ : turn (turn i) ≠ turn (turn j) := cycleIx.injective.ne n₁
  simp [jointAvg,orbit,rotate,aux i j ne,aux _ _ n₁,aux _ _ n₂]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.mirror_symm
#print axioms Phase.ThreeCalls.flip_turn
#print axioms Phase.ThreeCalls.flip_swap
#print axioms Phase.ThreeCalls.joint_reflects
#print axioms Phase.ThreeCalls.joint_cyclic
#print axioms Phase.ThreeCalls.last_reflects
#print axioms Phase.ThreeCalls.last_exchanged
#print axioms Phase.ThreeCalls.last_preserved
#print axioms Phase.ThreeCalls.diagonal_preserved

