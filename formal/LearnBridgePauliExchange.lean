import LearnBridgeFeedbackCalibration

/-!
# Swapping the exposed two-dimensional factor with a stored spin
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

def exchange : Op (Q (Q H)) :=
  join (join (first.comp first) (first.comp second))
    (join (second.comp first) (second.comp second))

omit [CompleteSpace H] in
theorem exchange_square : (exchange : Op (Q (Q H))) * exchange = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem exchange_star : star (exchange : Op (Q (Q H))) = exchange := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  simp only [exchange,inner_apply,fst_join,snd_join,ContinuousLinearMap.comp_apply,
    fst_apply,snd_apply]
  abel

omit [CompleteSpace H] in
theorem exchange_pauli (k : Fin 3) :
    (exchange : Op (Q (Q H))) * pauli k * exchange = lift (pauli k) := by
  fin_cases k <;> apply ContinuousLinearMap.ext <;> intro v <;> rfl

omit [CompleteSpace H] in
theorem lift_one : lift (1 : Op H) = 1 := diag_one

omit [CompleteSpace H] in
theorem lift_mul (A B : Op H) : lift (A*B) = lift A * lift B := diag_mul _ _ _ _

theorem exchange_conjugate (A : Op (Q H)) (k : Fin 3) :
    star (exchange * lift A) * pauli k * (exchange * lift A) =
      lift (star A * pauli k * A) := by
  rw [star_mul,exchange_star,star_lift,lift_mul,lift_mul,← exchange_pauli]
  simp only [mul_assoc]

#print axioms exchange_star
#print axioms exchange_pauli
#print axioms exchange_conjugate

end Actual
end Spin
end QuantumLearning.Control
