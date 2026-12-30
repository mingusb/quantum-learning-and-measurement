import OrderRotatePins

/-!
# Extension of the two-order apparatus to arbitrary qubit channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


open QuantumLearning.CombFactor

def both_full (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) :=
  Matrix.fromRows (whole v U) (relabelLab (relabelLab (whole w V)))

theorem both_diagonal (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) :
    both_full v w U V * copyBasis Ix = twoRows v w U V := by
  rw [both_full,Matrix.fromRows_mul,relabel_copy,relabel_copy,whole_diagonal,whole_diagonal]
  rfl

theorem both_normal {v w : PairIx → ℂ} {U V : Matrix Lab PairIx ℂ}
    (p : Prepared (Sum.elim v w)) (h : Isometric U) (k : Isometric V) :
    NormalOnChannels ((both_full v w U V)ᴴ * both_full v w U V) := by
  intro X Y Z hx hy hz
  rw [both_full,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
    relabel_gram,relabel_gram,Matrix.add_mul,trace_add,whole_rotate,whole_rotate,
    whole_normal _ h hx.2 hy.2 hz.2,whole_normal _ k hz.2 hx.2 hy.2]
  rw [Prepared,Fintype.sum_sum_type] at p
  exact p

theorem lift_two {B : Matrix ControlLab Ix ℂ} (p : TwoOrders B) :
    ∃ D : Matrix ControlLab Triple ℂ, D * copyBasis Ix = B ∧ NormalOnChannels (Dᴴ * D) := by
  obtain ⟨v,w,U,V,hn,h,k,rfl⟩ := p
  exact ⟨_,both_diagonal v w U V,both_normal hn h k⟩

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.both_diagonal
#print axioms Phase.ThreeCalls.both_normal
#print axioms Phase.ThreeCalls.lift_two

