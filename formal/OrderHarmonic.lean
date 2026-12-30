import OrderReduced
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The phase path and its Hamming-weight commutator
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

def phasePath (x : ℝ) := (3/4:ℂ) * Complex.exp (x*Complex.I)

def letterWeight (i : Fin 2) := (i.val : ℂ)
def bitValue (i j : Fin 2) : ℚ := if i = j then 1 else 3/4

theorem letter_phase (x : ℝ) (i j : Fin 2) :
    qubit (phasePath x) i j =
    (bitValue i j:ℂ)*Complex.exp (x*Complex.I*(letterWeight i - letterWeight j)) := by
  fin_cases i <;> fin_cases j <;>
    simp [phasePath,qubit,letterWeight,bitValue,← Complex.exp_conj,map_ofNat]

theorem weight_bits (i : Ix) :
    (weight i:ℂ) = letterWeight (high i) + letterWeight (mid i) + letterWeight (low i) := by
  fin_cases i <;> norm_num [weight,high,mid,low,letterWeight]

theorem corr_bits (i j : Ix) :
    corr i j = bitValue (high i) (high j) * bitValue (mid i) (mid j) *
      bitValue (low i) (low j) := by
  have p : ∀ i j : Ix, corr i j + (0:ℚ) =
      bitValue (high i) (high j) * bitValue (mid i) (mid j) *
      bitValue (low i) (low j) + 0 := by decide +kernel
  simpa only [add_zero] using p i j

theorem product_phase (x : ℝ) (i j : Ix) :
    state3 (phasePath x) (phasePath x) (phasePath x) i j =
      phaseState i j * Complex.exp ((x:ℂ)*Complex.I*((weight i:ℂ)-weight j)) := by
  rw [state3,Matrix.of_apply,letter_phase,letter_phase,letter_phase,
    phaseState,toC_apply,corr_bits,weight_bits,weight_bits]
  push_cast
  rw [show (x:ℂ)*Complex.I*(letterWeight (high i) + letterWeight (mid i) + letterWeight (low i)
      - (letterWeight (high j) + letterWeight (mid j) + letterWeight (low j))) =
      x*Complex.I*(letterWeight (high i) - letterWeight (high j))
      + x*Complex.I*(letterWeight (mid i) - letterWeight (mid j))
      + x*Complex.I*(letterWeight (low i) - letterWeight (low j)) by ring,
    Complex.exp_add,Complex.exp_add]
  ring

theorem phase_origin : state3 (phasePath 0) (phasePath 0) (phasePath 0) = phaseState := by
  ext i j
  rw [product_phase]
  simp

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.letter_phase
#print axioms Phase.ThreeCalls.weight_bits
#print axioms Phase.ThreeCalls.corr_bits
#print axioms Phase.ThreeCalls.product_phase
#print axioms Phase.ThreeCalls.phase_origin

