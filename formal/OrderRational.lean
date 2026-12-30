import OrderCube
import OrderSlice

/-!
# Exact rational arithmetic for tensors of three qubit channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

abbrev QMatrix := Matrix (Fin 8) (Fin 8) ℚ

def dot8 (M N : QMatrix) (i j : Fin 8) : ℚ :=
  M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j + M i 3 * N 3 j + M i 4 * N 4 j + M i 5 * N 5 j + M i 6 * N 6 j + M i 7 * N 7 j

theorem check8 (M N P : QMatrix) (h : ∀ i j, dot8 M N i j = P i j + (0 : ℚ)) : M*N = P := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_eight]
  simpa only [dot8, add_zero] using h i j

def corr : QMatrix := !![1, 3/4, 3/4, 9/16, 3/4, 9/16, 9/16, 27/64;
  3/4, 1, 9/16, 3/4, 9/16, 3/4, 27/64, 9/16;
  3/4, 9/16, 1, 3/4, 9/16, 27/64, 3/4, 9/16;
  9/16, 3/4, 3/4, 1, 27/64, 9/16, 9/16, 3/4;
  3/4, 9/16, 9/16, 27/64, 1, 3/4, 3/4, 9/16;
  9/16, 3/4, 27/64, 9/16, 3/4, 1, 9/16, 3/4;
  9/16, 27/64, 3/4, 9/16, 3/4, 9/16, 1, 3/4;
  27/64, 9/16, 9/16, 3/4, 9/16, 3/4, 3/4, 1]

def tangent : QMatrix := !![0, -3/4, -3/4, -9/8, -3/4, -9/8, -9/8, -81/64;
  3/4, 0, 0, -3/4, 0, -3/4, -27/64, -9/8;
  3/4, 0, 0, -3/4, 0, -27/64, -3/4, -9/8;
  9/8, 3/4, 3/4, 0, 27/64, 0, 0, -3/4;
  3/4, 0, 0, -27/64, 0, -3/4, -3/4, -9/8;
  9/8, 3/4, 27/64, 0, 3/4, 0, 0, -3/4;
  9/8, 27/64, 3/4, 0, 3/4, 0, 0, -3/4;
  81/64, 9/8, 9/8, 3/4, 9/8, 3/4, 3/4, 0]

def weight : Fin 8 → ℚ := ![0, 1, 1, 2, 1, 2, 2, 3]

set_option synthInstance.maxSize 4096

theorem phase_commutator :
    diagonal weight * corr - corr * diagonal weight = tangent := by
  have q : ∀ i j : Fin 8, weight i * corr i j - corr i j * weight j = tangent i j + (0 : ℚ) := by
    decide +kernel
  ext i j
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal]
  simpa using q i j

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.check8
#print axioms Phase.ThreeCalls.phase_commutator

