import EchoTwoCircuit
import EchoObstructSeparate

/-!
# Measurement of the two-group output on the plus state

Its off-diagonal observable is exactly 1 - 2 sin⁴(u) - 2i sin²(u) cos²(u).
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.UnitaryMemory

theorem echoTwo_formula (u : ℝ) :
    echoStateObs (echoTwoMatrix u) = echoC (Real.sin u ^ 2) := by
  have h := Real.cos_sq_add_sin_sq u
  have hq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  apply Complex.ext <;>
    simp [echoStateObs, echoPlusOut, echoPlus, echoTwoMatrix, echoC, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  · linear_combination (Real.sin u ^ 2 * Real.cos u ^ 2)*hq +
      (Real.cos u ^ 2 + Real.sin u ^ 2 + 1)*h
  · linear_combination -(2 * Real.sin u ^ 2)*h

theorem echoTwo_observable (m : ℕ) (t : ℝ) :
    echoStateObs (echoTwo m (echoZ t)) = echoC (Real.sin (((m/2 : ℕ) : ℝ)*t) ^ 2) := by
  rw [echoTwo_eq, echoTwo_formula]

def echoTwoPadded (m : ℕ) (V X : Mat (Fin 2)) : Mat (Fin 2) :=
  let U := (V ^ (m%2)) ⊗ₖ echoTwo m V
  QuantumLearning.CombFactor.traceOut (U * (echoPlus ⊗ₖ X) * Uᴴ)

theorem echoTwoPadded_eq (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) (X : Mat (Fin 2)) :
    echoTwoPadded m V X = echoTwo m V * X * (echoTwo m V)ᴴ := by
  have hpow : (V ^ (m%2))ᴴ * V ^ (m%2) = 1 :=
    mem_unitaryGroup_iff'.mp (pow_mem (mem_unitaryGroup_iff'.mpr hv) (m%2))
  have ht := echoPlusOut_trace hpow
  dsimp only [echoTwoPadded]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  ext i j : 1
  simp only [QuantumLearning.CombFactor.traceOut, Matrix.of_apply, Matrix.kroneckerMap_apply,
    ← Finset.sum_mul]
  change (echoPlusOut (V ^ (m%2))).trace * _ = _
  rw [ht, one_mul]

theorem echoTwoPadded_state (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) :
    echoTwoPadded m V echoPlus = echoPlusOut (echoTwo m V) :=
  echoTwoPadded_eq m hv _

#print axioms echoTwo_formula
#print axioms echoTwo_observable
#print axioms echoTwoPadded_eq
#print axioms echoTwoPadded_state
end Phase.UnitaryMemory
