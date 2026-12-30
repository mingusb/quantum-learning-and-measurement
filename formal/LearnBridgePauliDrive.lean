import LearnBridgePauliExchange

/-!
# A finite ancilla, entangled input and arbitrary measurable unitary controls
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

structure Drive (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  input : Q H
  unit : ‖input‖ = 1
  U : ℝ → Op (Q H)
  strong : StronglyMeasurable U
  left : ∀ t, star (U t) * U t = 1
  right : ∀ t, U t * star (U t) = 1

namespace Drive
variable (R : Drive H)

def axis (k : Fin 3) (t : ℝ) := star (R.U t) * pauli k * R.U t

theorem axis_self (k : Fin 3) (t : ℝ) : star (R.axis k t) = R.axis k t := by
  rw [axis,star_mul,star_mul,star_star,star_pauli,mul_assoc]

theorem axis_bound (k : Fin 3) (t : ℝ) : ‖R.axis k t‖ ≤ 1 := by
  have hu : ‖R.U t‖ ≤ 1 := by
    apply Volterra.iso_le
    rw [← ContinuousLinearMap.star_eq_adjoint,R.left]
  exact mul_contract (mul_contract ((norm_star _).le.trans hu) (norm_pauli _)) hu

def system : Bath (Q H) 1 where
  e := R.input
  unit := R.unit
  field := R.axis
  hermitian k t u v := by
    have hs := R.axis_self k t
    rw [ContinuousLinearMap.star_eq_adjoint] at hs
    simpa only [hs] using ContinuousLinearMap.adjoint_inner_left (R.axis k t) v u
  bochner k := (show Continuous (fun A : Op (Q H) => star A * pauli k * A) from
    by fun_prop).comp_stronglyMeasurable R.strong
  bound := R.axis_bound

def bare : Drive ℂ where
  input := prepare false (1:ℂ)
  unit := (Register.prepare_unit _ _).trans norm_one
  U _ := 1
  strong := stronglyMeasurable_const
  left _ := by simp
  right _ := by simp

theorem bare_axis (k : Fin 3) (t : ℝ) : bare.system.field k t = pauli k := by
  change star (1:Op (Q ℂ)) * pauli k * 1 = _
  simp

theorem late_left (t : ℝ) : star (exchange * lift (R.U t)) * (exchange * lift (R.U t)) = 1 := by
  rw [star_mul,star_lift,exchange_star,mul_assoc,← mul_assoc exchange,
    exchange_square,one_mul,← lift_mul,R.left,lift_one]

theorem late_right (t : ℝ) : (exchange * lift (R.U t)) * star (exchange * lift (R.U t)) = 1 := by
  rw [star_mul,star_lift,exchange_star,mul_assoc,← mul_assoc (lift _),
    ← lift_mul,R.right,lift_one,one_mul,exchange_square]

#print axioms system
#print axioms bare_axis
#print axioms late_left

end Drive
end Actual
end Spin
end QuantumLearning.Control
