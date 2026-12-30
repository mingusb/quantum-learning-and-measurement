import OrderCoherent

/-!
# Tracing the output at the prescribed final call
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

def pairState (x y : ℂ) : Mat PairIx := Matrix.of fun i j =>
  qubit x (high (place 0 i)) (high (place 0 j)) *
  qubit y (mid (place 0 i)) (mid (place 0 j))

theorem qubit_diag (x : ℂ) (i : Bit) : qubit x i i = 1 := by
  fin_cases i <;> rfl

theorem pair_diag (x y : ℂ) (i : PairIx) : pairState x y i i = 1 := by
  rw [pairState,Matrix.of_apply,qubit_diag,qubit_diag,mul_one]

theorem state_diag (x y z : ℂ) (i : Ix) : state3 x y z i i = 1 := by
  rw [state3,Matrix.of_apply,qubit_diag,qubit_diag,qubit_diag,mul_one,mul_one]

theorem leading (z : Bit) (i : PairIx) :
    high (place z i) = high (place 0 i) ∧ mid (place z i) = mid (place 0 i) := by
  fin_cases z <;> fin_cases i <;> decide +kernel

theorem pair_entry (x y z : ℂ) (a b : Bit) (i j : PairIx) :
    state3 x y z (place a i) (place b j) = pairState x y i j * qubit z a b := by
  rw [state3,Matrix.of_apply,(leading a i).1,(leading b j).1,(leading a i).2,
    (leading b j).2,(unpack a i).1,(unpack b j).1]
  rfl

theorem double_sum (f : Ix → Ix → ℂ) :
    (∑ i, ∑ j, f i j) = ∑ a, ∑ i, ∑ b, ∑ j, f (place a i) (place b j) := by
  have h (g : Ix → ℂ) : (∑ i, g i) = ∑ a, ∑ i, g (place a i) := by
    simpa only [halves,Equiv.coe_fn_mk,Fintype.sum_prod_type] using (halves.sum_comp g).symm
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h _

theorem eval_layers {F : CM} (h : Last F) (x y z : ℂ) :
    eval3 F x y z = (layers F * pairState x y).trace := by
  rw [layers,Matrix.sum_mul,Matrix.trace_sum,eval3]
  simp only [Matrix.trace, Matrix.diag_apply,Matrix.mul_apply]
  rw [double_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro j _
    rw [pair_entry,qubit_diag,mul_one]
    rfl
  · intro b _ nb
    apply Finset.sum_eq_zero
    intro j _
    rw [h (place a i) (place b j) (by rw [(unpack a i).1,(unpack b j).1];exact nb.symm),
      zero_mul]
  · simp

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.qubit_diag
#print axioms Phase.ThreeCalls.pair_diag
#print axioms Phase.ThreeCalls.state_diag
#print axioms Phase.ThreeCalls.leading
#print axioms Phase.ThreeCalls.pair_entry
#print axioms Phase.ThreeCalls.double_sum
#print axioms Phase.ThreeCalls.eval_layers

