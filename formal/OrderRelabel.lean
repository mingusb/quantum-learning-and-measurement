import OrderOrbit

/-!
# Relabelling, reflection and the law of a three-slot experiment
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

theorem turn3 (i : Ix) : turn (turn (turn i)) = i := by
  fin_cases i <;> rfl

theorem sw2 (i : Ix) : firstTwo (firstTwo i) = i := by
  fin_cases i <;> rfl

theorem rev2 (i : Ix) : flipBits (flipBits i) = i := by
  fin_cases i <;> rfl

def cycleIx : Ix ≃ Ix := ⟨turn,fun i => turn (turn i), turn3,turn3⟩
def swapIx : Ix ≃ Ix := ⟨firstTwo,firstTwo,sw2,sw2⟩
def oppositeIx : Ix ≃ Ix := ⟨flipBits,flipBits,rev2,rev2⟩

theorem bits (i : Ix) :
    high (turn i) = mid i ∧ mid (turn i) = low i ∧ low (turn i) = high i ∧
    high (firstTwo i) = mid i ∧ mid (firstTwo i) = high i ∧ low (firstTwo i) = low i ∧
    high (flipBits i) = Fin.rev (high i) ∧ mid (flipBits i) = Fin.rev (mid i) ∧
    low (flipBits i) = Fin.rev (low i) ∧
    flipBits (turn i) = turn (flipBits i) ∧ flipBits (firstTwo i) = firstTwo (flipBits i) := by
  fin_cases i <;> decide +kernel

theorem reverse_code (i j : Fin 2) : code (Fin.rev j) (Fin.rev i) = code i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem trace_permute (M N : CM) (e : Ix ≃ Ix) :
    (M.submatrix e e * N.submatrix e e).trace = (M * N).trace := by
  rw [Matrix.submatrix_mul_equiv M N e e e]
  exact e.sum_comp fun i => (M*N) i i

theorem trace_reflect (M N : CM) :
    (reflect M * reflect N).trace = (M*N).trace := by
  refine (trace_permute Mᵀ Nᵀ oppositeIx).trans ?_
  rw [← Matrix.transpose_mul, trace_transpose, trace_mul_comm]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.turn3
#print axioms Phase.ThreeCalls.sw2
#print axioms Phase.ThreeCalls.rev2
#print axioms Phase.ThreeCalls.bits
#print axioms Phase.ThreeCalls.reverse_code
#print axioms Phase.ThreeCalls.trace_permute
#print axioms Phase.ThreeCalls.trace_reflect

