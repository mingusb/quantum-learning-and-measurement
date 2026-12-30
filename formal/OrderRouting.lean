import OrderInput

/-!
# Input-controlled routing and the last use of the channel
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

open QuantumLearning.CombFactor

def routed (W : Bit → Mat PairIx) : Matrix Lab Ix ℂ :=
  Matrix.of fun i j => if i.1 = low j then W i.1 i.2 (pairBits j) else 0

def lastRows (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) :=
  routed (splitRows (U * diagonal v))

theorem routed_gram (W : Bit → Mat PairIx) (i j : Ix) :
    ((routed W)ᴴ * routed W) i j =
      if low i = low j then ((W (low i))ᴴ * W (low i)) (pairBits i) (pairBits j)
      else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (low i)]
  · by_cases e : low i = low j
    · simp [routed,← e,Matrix.mul_apply]
    · simp [routed,e]
  · intro b _ hb
    simp [routed,hb]
  · simp

theorem routed_final (W : Bit → Mat PairIx) : Last ((routed W)ᴴ*routed W) := by
  intro i j h
  rw [routed_gram, ite_eq_right h]

theorem routed_layers (W : Bit → Mat PairIx) :
    layers ((routed W)ᴴ*routed W) = (listMatrix W)ᴴ * listMatrix W := by
  rw [list_gram,layers]
  apply Finset.sum_congr rfl
  intro z _
  ext i j
  rw [layer,Matrix.submatrix_apply,routed_gram,
    (unpack z i).1,(unpack z j).1,(unpack z i).2,(unpack z j).2,ite_eq_left rfl]

theorem rows_layers {U : Matrix Lab PairIx ℂ} (hu : Isometric U) (v : PairIx → ℂ) :
    layers ((lastRows v U)ᴴ * lastRows v U) = (diagonal v)ᴴ * diagonal v := by
  rw [lastRows,routed_layers]
  change (U * diagonal v)ᴴ * (U * diagonal v) = _
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ, hu, Matrix.mul_one]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.routed_gram
#print axioms Phase.ThreeCalls.routed_final
#print axioms Phase.ThreeCalls.routed_layers
#print axioms Phase.ThreeCalls.rows_layers

