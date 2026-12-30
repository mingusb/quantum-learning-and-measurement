import OrderVelocity

/-!
# Trace pairing for rational Fisher bounds
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

open Metrology

def tr8 (M N : QMatrix) : ℚ :=
  dot8 M N 0 0 + dot8 M N 1 1 + dot8 M N 2 2 + dot8 M N 3 3 + dot8 M N 4 4 + dot8 M N 5 5 + dot8 M N 6 6 + dot8 M N 7 7

theorem tr8_eq (M N : QMatrix) : tr8 M N = (M*N).trace := by
  rw [Matrix.trace, Fin.sum_univ_eight]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_eight, tr8, dot8]

theorem trace_pair (M N : QMatrix) : rp (toC M) (toC N) = (tr8 M N : ℝ) := by
  rw [rp, ← toC_mul, tr8_eq, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, toC_apply, Complex.re_sum, Complex.ratCast_re, Rat.cast_sum]

theorem scored {F V L G : QMatrix} (w : Velocity F V L G) (j : ℚ) (h : tr8 F G = j) :
    ∃ H : Fin 8 → CM, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = toC F ∧
      oneFisher H phaseState phaseDerivative = (j : ℝ) := by
  rw [← h, ← trace_pair]
  exact lower_design w

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.tr8_eq
#print axioms Phase.ThreeCalls.trace_pair
#print axioms Phase.ThreeCalls.scored

