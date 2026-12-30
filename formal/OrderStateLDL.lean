import OrderComplex

/-!
# Positive pivots for the state matrix
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

def statechol : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  3/4, 1, 0, 0, 0, 0, 0, 0;
  3/4, 0, 1, 0, 0, 0, 0, 0;
  9/16, 3/4, 3/4, 1, 0, 0, 0, 0;
  3/4, 0, 0, 0, 1, 0, 0, 0;
  9/16, 3/4, 0, 0, 3/4, 1, 0, 0;
  9/16, 0, 3/4, 0, 3/4, 0, 1, 0;
  27/64, 9/16, 9/16, 3/4, 9/16, 3/4, 3/4, 1]

def statepivots : Fin 8 → ℚ := ![1, 7/16, 7/16, 49/256, 7/16, 49/256, 49/256, 343/4096]

def stateinv : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  -3/4, 1, 0, 0, 0, 0, 0, 0;
  -3/4, 0, 1, 0, 0, 0, 0, 0;
  9/16, -3/4, -3/4, 1, 0, 0, 0, 0;
  -3/4, 0, 0, 0, 1, 0, 0, 0;
  9/16, -3/4, 0, 0, -3/4, 1, 0, 0;
  9/16, 0, -3/4, 0, -3/4, 0, 1, 0;
  -27/64, 9/16, 9/16, -3/4, 9/16, -3/4, -3/4, 1]

theorem state_pd : (toC corr).PosDef := by
  apply factor_positive (L:=statechol) (W:=stateinv) (d:=statepivots)
    (M:= Matrix.of fun i j => statechol i j * statepivots j)
  · decide +kernel
  · apply check8
    decide +kernel
  · ext i j
    rw [mul_diagonal,Matrix.of_apply]
  · apply check8
    decide +kernel

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.state_pd

