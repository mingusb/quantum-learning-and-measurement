import LearnBridgeCascade

/-!
# Scalar response and the leading operator product
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}

def evalState (e : E) : Action E →L[ℂ] ℂ :=
  (expect e).comp (ContinuousLinearMap.apply ℂ (Op E) (1 : Op E))

omit [CompleteSpace E] in
theorem evalState_apply (e : E) (L : Action E) : evalState e L = expect e (L 1) := rfl

omit [CompleteSpace E] in
theorem evalState_bound {e : E} (he : ‖e‖ = 1) (L : Action E) :
    ‖evalState e L‖ ≤ ‖L‖ := by
  rw [evalState_apply, expect_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [he, one_mul]
  refine ((L 1).le_opNorm e).trans ?_
  rw [he, mul_one]
  exact (L.le_opNorm (1 : Op E)).trans
    (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

def coeff (ps : List (Pulse E R)) (e : E) (j : ℕ) := evalState e (cascade ps j)

theorem coeff_controlled (ps : List (Pulse E R)) {e : E} (he : ‖e‖ = 1) :
    Controlled (coeff ps e) ((R+R)*ps.length) :=
  (cascade_controlled ps).linear (evalState_bound he)

theorem coeff_lead (ps : List (Pulse E R)) (e : E) :
    coeff ps e ps.length = expect e (lead ps) := by
  rw [coeff, evalState_apply, cascade_lead]

theorem coeff_next (ps : List (Pulse E R)) (e : E) : coeff ps e (ps.length + 1) = 0 := by
  rw [coeff, cascade_next]
  exact (evalState e).map_zero

theorem coeff_tsum (ps : List (Pulse E R)) (e : E) (hx : |x| ≤ 1) :
    (∑' j, coeff ps e j * (x : ℂ)^j) = expect e (value (cascade ps) x 1) := by
  rw [← evalState_apply, ← value_linear (cascade_controlled ps) (evalState e) hx]
  refine tsum_congr fun j => ?_
  rw [smul_eq_mul, mul_comm]
  rfl

#print axioms coeff_controlled
#print axioms coeff_lead
#print axioms coeff_tsum

end QuantumLearning.Control.Probe
