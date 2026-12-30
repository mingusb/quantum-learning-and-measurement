import LearnBridgeInsertion
import Mathlib.Tactic.Module

/-!
# Preparing X-plus and measuring in the Y basis
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}
variable {u v : ℕ → Op E} {D D' : Op E}

/-- The two Kraus operators after the X-plus preparation and Y measurement.
The two factors of the inverse square root of two give the half. -/
def yBranch (y : Bool) (U V : Op E) : Op E :=
  (2:ℂ)⁻¹ • (U + (if y then -Complex.I else Complex.I) • V)

def effect (K X : Op E) := ContinuousLinearMap.adjoint K * X * K

theorem y_signed (U V X : Op E) :
    effect (yBranch true U V) X - effect (yBranch false U V) X =
    (2:ℂ)⁻¹ • (Complex.I • (ContinuousLinearMap.adjoint V * X * U) +
      (-Complex.I) • (ContinuousLinearMap.adjoint U * X * V)) := by
  simp only [effect, yBranch, ite_true, Bool.false_eq_true, ite_false, map_smulₛₗ,
    map_add, map_inv₀, map_ofNat, map_neg, Complex.conj_I, neg_neg,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

theorem y_total (U V X : Op E) :
    effect (yBranch true U V) X + effect (yBranch false U V) X =
    (2:ℂ)⁻¹ • (effect U X + effect V X) := by
  simp only [effect, yBranch, ite_true, Bool.false_eq_true, ite_false, map_smulₛₗ,
    map_add, map_inv₀, map_ofNat, map_neg, Complex.conj_I, neg_neg,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  match_scalars <;> ring_nf
  rw [Complex.I_sq]
  ring

omit [CompleteSpace E] in
theorem act_smul (c : ℂ) (L : Action E) (X : Op E) : (c • L) X = c • L X := rfl

omit [CompleteSpace E] in
theorem act_add (L M : Action E) (X : Op E) : (L+M) X = L X + M X := rfl

theorem value_quadrature (hu : Controlled u R) (hx : |x| ≤ 1) (X : Op E) :
    value (quadrature u) x X =
    effect (yBranch true (value u x) (value u (-x))) X -
    effect (yBranch false (value u x) (value u (-x))) X := by
  have hv := reflected_controlled hu
  rw [quadrature, value_mean ((sandwich_controlled hv hu).phase Complex.norm_I.le)
    ((sandwich_controlled hu hv).phase (by rw [norm_neg, Complex.norm_I])) hx,
    value_phase _ (sandwich_controlled hv hu) hx,
    value_phase _ (sandwich_controlled hu hv) hx, act_smul,
    act_add, act_smul, act_smul,
    value_sandwich hv hu hx, value_sandwich hu hv hx, value_reflected, y_signed]

#print axioms y_total
#print axioms value_quadrature

end QuantumLearning.Control.Probe
