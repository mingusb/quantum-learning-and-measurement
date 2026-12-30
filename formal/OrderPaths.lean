import OrderKraus

/-!
# Interference of the two orders with the environments kept in label order
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


def first_pair (v : PairIx → ℂ) (x y : PathAmp) (i : PairIx) : ℂ :=
  v i * (x (high (place 0 i)) * y (mid (place 0 i)))

def then_last (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) (x y z : PathAmp) (i : Lab) : ℂ :=
  (U *ᵥ first_pair v x y) i * z i.1

def both_orders (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (x y z : PathAmp) :=
  Sum.elim (then_last v U x y z) (then_last w V z x y)

theorem first_then_last (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) (x y z : PathAmp) :
    lastRows v U *ᵥ gates x y z = then_last v U x y z := by
  funext i
  have h (g : Ix → ℂ) : (∑ i, g i) = ∑ a, ∑ i, g (place a i) := by
    simpa only [halves,Equiv.coe_fn_mk,Fintype.sum_prod_type] using (halves.sum_comp g).symm
  obtain ⟨a,i⟩ := i
  rw [mulVec,dotProduct,h]
  simp only [lastRows,routed,splitRows,Matrix.of_apply,(unpack _ _).1,(unpack _ _).2,
    mul_diagonal,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,gates,(leading _ _).1,(leading _ _).2,
    then_last,mulVec,dotProduct,first_pair,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem cycle_gates (x y z : PathAmp) (B : Matrix Lab Ix ℂ) :
    cols (cols B) *ᵥ gates x y z = B *ᵥ gates z x y := by
  funext i
  have h (g : Ix → ℂ) : ∑ j, g j = ∑ j, g (turn j) := (cycleIx.sum_comp g).symm
  rw [mulVec,dotProduct,h]
  simp only [cols,Matrix.submatrix_apply,id_eq,turn3,gates,(bits _).1,(bits _).2.1,
    (bits _).2.2.1,mulVec,dotProduct]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem controlled_paths (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (x y z : PathAmp) :
    twoRows v w U V *ᵥ gates x y z = both_orders v w U V x y z := by
  funext i
  cases i with
  | inl i => exact congrFun (first_then_last v U x y z) i
  | inr i => exact congrFun ((cycle_gates x y z (lastRows w V)).trans
      (first_then_last w V z x y)) i

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.first_then_last
#print axioms Phase.ThreeCalls.cycle_gates
#print axioms Phase.ThreeCalls.controlled_paths

