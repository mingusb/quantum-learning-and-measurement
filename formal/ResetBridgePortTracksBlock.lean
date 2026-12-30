import ResetBridgePortTracks
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

def chord (i j : O) (U : Mat n) := atom i j ⊗ₖ Uᴴ

omit [Fintype n] [DecidableEq n] [Nonempty n] [Fintype O] in
lemma chord_star (i j : O) (U : Mat n) : (chord i j U)ᴴ = atom j i ⊗ₖ U := by
  rw [chord,conjTranspose_kronecker,atom_star,conjTranspose_conjTranspose]

omit [Nonempty n] [DecidableEq n] in
lemma Tracks.main_block (h : Tracks A B U) (i j : O) :
    (fromBlocks (CombFactor.carry O A) (chord i j U) (chord i j U)ᴴ (atom j j ⊗ₖ B)).PosSemidef := by
  have hh := posSemidef_self_mul_conjTranspose (fromRows (CombFactor.carry O A) (atom j i ⊗ₖ U))
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
    carry_adjoint,h.left.isHermitian.eq,conjTranspose_kronecker,atom_star,carry_mul,h.left_sq,
    ← mul_kronecker_mul,atom_mul,h.target] at hh
  unfold CombFactor.carry at hh ⊢
  rw [← mul_kronecker_mul,Matrix.one_mul,h.initial_star,← mul_kronecker_mul,
    Matrix.mul_one,h.initial] at hh
  rw [chord_star]
  exact hh

omit [Nonempty n] [DecidableEq n] in
lemma Tracks.spare_block (h : Tracks A B U) (j : O) :
    (fromBlocks (0:Mat (O × n)) 0 0 ((1-atom j j) ⊗ₖ B)).PosSemidef := by
  let J := 1-atom j j
  have hj : J * J = J := by
    rw [show J = 1-atom j j from rfl,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      Matrix.one_mul,atom_mul,sub_self,sub_zero]
  have hs : Jᴴ = J := (atom_complement j).isHermitian.eq
  have hh := posSemidef_self_mul_conjTranspose (fromRows (0:Mat (O × n)) (J ⊗ₖ B))
  rwa [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
    conjTranspose_zero,conjTranspose_kronecker,hs,h.right.isHermitian.eq,
    Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero,← mul_kronecker_mul,hj,h.right_sq] at hh

omit [Nonempty n] [DecidableEq n] in
theorem Tracks.block (h : Tracks A B U) (i j : O) :
    (fromBlocks (CombFactor.carry O A) (chord i j U) (chord i j U)ᴴ (CombFactor.carry O B)).PosSemidef := by
  have hh := (h.main_block i j).add (h.spare_block j)
  rwa [fromBlocks_add,add_zero,add_zero,add_zero,← add_kronecker,add_sub_cancel] at hh

omit [Nonempty n] [DecidableEq n] in
theorem Tracks.scaled_block (h : Tracks A B U) (i j : O) (hr : 0 ≤ r) :
    (fromBlocks (r • CombFactor.carry O A) (r • chord i j U)
      (r • chord i j U)ᴴ (r • CombFactor.carry O B)).PosSemidef := by
  rw [conjTranspose_smul,star_trivial,← fromBlocks_smul]
  exact (h.block i j).smul hr

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.Tracks.block
#print axioms QuantumLearning.Reset.Reuse.Compete.Tracks.scaled_block
