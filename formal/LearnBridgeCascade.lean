import LearnBridgeSignParity

/-!
# Chronological concatenation with one qubit reinitialization per cell
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}
variable {u v : ℕ → Op E} {D D' : Op E}

structure Pulse (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : ℝ) where
  side : Bool
  u : ℕ → Op E
  D : Op E
  control : Controlled u R
  jet : Jet u D
  hermitian : ContinuousLinearMap.adjoint D = D
  isometry : IsometrySeries u

def cascade : List (Pulse E R) → ℕ → Action E
  | [] => constant 1
  | p :: ps => convolve (selected p.side p.u) (cascade ps)

def lead (ps : List (Pulse E R)) : Op E := ps.foldr (fun p X => put p.side p.D X) 1

theorem cascade_controlled (ps : List (Pulse E R)) :
    Controlled (cascade ps) ((R+R)*ps.length) := by
  induction ps with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, mul_zero, cascade]
    exact controlled_constant ContinuousLinearMap.norm_id_le
  | cons p ps ih =>
    rw [cascade, List.length_cons, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, add_comm (_*(ps.length : ℝ))]
    exact (selected_controlled p.side p.control).convolve ih

theorem begins_pulse (p : Pulse E R) : Begins (selected p.side p.u) 1 := by
  intro n hn
  obtain rfl : n = 0 := by omega
  exact zero_selected _ p.jet.1

theorem cascade_begins (ps : List (Pulse E R)) : Begins (cascade ps) ps.length := by
  induction ps with
  | nil => exact fun n hn => (Nat.not_lt_zero _ hn).elim
  | cons p ps ih =>
    rw [cascade, List.length_cons, add_comm]
    exact (begins_pulse p).convolve ih

theorem cascade_lead (ps : List (Pulse E R)) : cascade ps ps.length 1 = lead ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [cascade, List.length_cons, add_comm, leading_product (begins_pulse p) (cascade_begins ps)]
    change selected p.side p.u 1 (cascade ps ps.length 1) = _
    rw [ih, linear_selected _ p.jet p.hermitian]
    rfl

theorem cascade_next (ps : List (Pulse E R)) : cascade ps (ps.length+1) = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [cascade, List.length_cons, convolve]
    apply sum_eq_zero
    intro i him
    have h₀ := mem_range.mp him
    by_cases hi : i = 1
    · rw [hi, Nat.add_sub_cancel, ih, mul_zero]
    by_cases hi' : i ≤ 2
    · have he : Even i := by interval_cases i <;> simp_all
      rw [selected_even _ _ he, zero_mul]
    rw [cascade_begins ps _ (by omega : ps.length+1+1-i < ps.length), mul_zero]

#print axioms cascade_controlled
#print axioms cascade_lead
#print axioms cascade_next

end QuantumLearning.Control.Probe
