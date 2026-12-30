import OrderComplex
import OrderParallelWitness

/-!
# Positive pivots for the parallel matrix
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

def parallelchol : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 1]

def parallelpivots : Fin 8 → ℚ := ![74767/250000, 50233/750000, 50233/750000, 50233/750000, 50233/750000, 50233/750000, 50233/750000, 74767/250000]

def parallelinv : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 1]

theorem parallel_pd : (toC parallelF).PosDef := by
  apply factor_positive (L:=parallelchol) (W:=parallelinv) (d:=parallelpivots)
    (M:= Matrix.of fun i j => parallelchol i j * parallelpivots j)
  · decide +kernel
  · apply check8
    decide +kernel
  · ext i j
    rw [mul_diagonal,Matrix.of_apply]
  · apply check8
    decide +kernel

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.parallel_pd

