import EchoObstructQubit

/-!
# Exact commutator multiplication

The off-diagonal entry has a purely imaginary square.  This gives the
state and channel the same real observable component.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexConjugate

def echoC (y : ℝ) : ℂ := ⟨1 - 2*y^2, -(2*y*(1-y))⟩

def echoD (u : ℝ) : ℂ :=
  ⟨-2 * Real.sin u^3 * Real.cos u, 2 * Real.sin u^3 * Real.cos u⟩

set_option maxHeartbeats 1000000 in
theorem echoComm_eq (u : ℝ) :
    let c := echoC (Real.sin u ^ 2)
    let d := echoD u
    echoComm u = !![c,d; -conj d,conj c] := by
  have h := Real.cos_sq_add_sin_sq u
  dsimp only
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoComm, echoX, echoY,
      echoC, echoD, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (Real.cos u ^ 2 + Real.sin u ^ 2 + 1)*h
  · linear_combination -(2 * Real.sin u ^ 2)*h
  · ring
  · ring
  · ring
  · ring
  · linear_combination (Real.cos u ^ 2 + Real.sin u ^ 2 + 1)*h
  · linear_combination (2 * Real.sin u ^ 2)*h

theorem echoD_sq (u : ℝ) :
    let y := Real.sin u ^ 2
    echoD u ^ 2 = (⟨0, -(8*y^3*(1-y))⟩ : ℂ) := by
  dsimp only
  apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoD, pow_two]
  · linear_combination -(8 * Real.sin u ^ 6) * Real.cos_sq_add_sin_sq u

theorem echoD_abs_sq (u : ℝ) :
    let y := Real.sin u ^ 2
    ‖echoD u‖^2 = 8*y^3*(1-y) := by
  dsimp only
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoD]
  linear_combination (8 * Real.sin u ^ 6) * Real.cos_sq_add_sin_sq u

theorem echoChannel_formula (u : ℝ) :
    echoChannelObs (echoComm u) = echoC (Real.sin u ^ 2) ^ 2 := by
  rw [echoComm_eq]
  simp [echoChannelObs, echoChoi, choiOp, vecMulVec, choiKet, pow_two]

theorem echoState_formula (u : ℝ) :
    echoStateObs (echoComm u) = echoC (Real.sin u ^ 2) ^ 2 - echoD u ^ 2 := by
  rw [echoComm_eq]
  simp [echoStateObs, echoPlusOut, echoPlus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  ring

theorem echoChannel_norm (u : ℝ) :
    let y := Real.sin u ^ 2
    ‖echoChannelObs (echoComm u)‖ = 1 - 8*y^3*(1-y) := by
  dsimp only
  rw [echoChannel_formula, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [-Complex.ofReal_sin, echoC]
  ring

def echoTarget (state : Bool) (u : ℝ) : ℂ :=
  if state then echoStateObs (echoComm u) else echoChannelObs (echoComm u)

theorem echoTarget_re (state : Bool) (u : ℝ) :
    let y := Real.sin u ^ 2
    (echoTarget state u).re = 1 - 8*y^2 + 8*y^3 := by
  cases state <;> simp only [echoTarget, echoState_formula, echoChannel_formula, echoD_sq] <;>
    simp [-Complex.ofReal_sin, echoC, pow_two] <;> ring

theorem echoTarget_im (state : Bool) (u : ℝ) :
    let y := Real.sin u ^ 2;
    -(echoTarget state u).im = 4*y*(1-y)* (1 - (if state then 4 else 2)* y^2) := by
  cases state <;> simp only [echoTarget, echoState_formula, echoChannel_formula, echoD_sq] <;>
    simp [-Complex.ofReal_sin, echoC, pow_two] <;> ring

theorem echoTarget_zero (state : Bool) : echoTarget state 0 = 1 := by
  apply Complex.ext <;> simp [echoTarget_re, show (echoTarget state 0).im = 0 by
    simpa using echoTarget_im state 0]

#print axioms echoComm_eq
#print axioms echoD_sq
#print axioms echoD_abs_sq
#print axioms echoChannel_formula
#print axioms echoState_formula
#print axioms echoChannel_norm
#print axioms echoTarget_re
#print axioms echoTarget_im
#print axioms echoTarget_zero

end Phase.UnitaryMemory
