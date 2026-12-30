import OrderComplex
import OrderFixedWitness

/-!
# Positive pivots for the fixed matrix
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

def fixedchol : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0;
  -2911/36126, 0, 1, 0, 0, 0, 0, 0;
  0, 2911/3652, 0, 1, 0, 0, 0, 0;
  -2911/36126, 0, -8473921/176166065, 0, 1, 0, 0, 0;
  0, 2911/3652, 0, -8473921/10191451, 0, 1, 0, 0;
  0, 0, 105162786/176166065, 0, 52581393/83846072, 0, 1, 0;
  0, 0, 0, -10630972/10191451, 0, -5315486/858765, 0, 1]

def fixedpivots : Fin 8 → ℚ := ![18063/50000, 913/25000, 35233213/722520000, 10191451/365200000, 53567159249/1101037906250, 877829583/101914510000, 38492449/4192303600000, 38492449/42938250000]

def fixedinv : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0;
  2911/36126, 0, 1, 0, 0, 0, 0, 0;
  0, -2911/3652, 0, 1, 0, 0, 0, 0;
  14878121/176166065, 0, 8473921/176166065, 0, 1, 0, 0, 0;
  0, -14878121/10191451, 0, 8473921/10191451, 0, 1, 0, 0;
  -8473921/83846072, 0, -52581393/83846072, 0, -52581393/83846072, 0, 1, 0;
  0, -8473921/858765, 0, 5315486/858765, 0, 5315486/858765, 0, 1]

theorem fixed_pd : (toC fixedF).PosDef := by
  apply factor_positive (L:=fixedchol) (W:=fixedinv) (d:=fixedpivots)
    (M:= Matrix.of fun i j => fixedchol i j * fixedpivots j)
  · decide +kernel
  · apply check8
    decide +kernel
  · ext i j
    rw [mul_diagonal,Matrix.of_apply]
  · apply check8
    decide +kernel

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.fixed_pd

