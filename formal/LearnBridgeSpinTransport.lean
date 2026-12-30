import LearnBridgeSpinNatural

/-!
# The laboratory Hamiltonian on an embedded spin
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

open Setting
namespace Register

theorem matches_rotation (j : Fin 3) :
    Matches (rotate j : Op (Q E)) (rotate j : Op (Q H)) := by
  unfold rotate
  split
  · exact Matches.id
  exact ((matches_pauli j).add (matches_pauli 2)).smul _

theorem matches_pulse (g : Choice) :
    Matches (pulse g : Op (Q E)) (pulse g : Op (Q H)) := by
  cases g with
  | none => exact Matches.id
  | some i => exact matches_pauli i

variable [CompleteSpace E] [CompleteSpace H]

def orientedSpin (j : Fin 3) (g : Choice) (k : Fin 3) : Op (Q E) :=
  star (gate j g) * pauli k * gate j g

theorem orientedSpin_star (j : Fin 3) (g : Choice) (k : Fin 3) :
    star (orientedSpin j g k : Op (Q E)) = orientedSpin j g k := by
  rw [orientedSpin,star_mul,star_mul,star_star,star_pauli,mul_assoc]

theorem orientedSpin_norm (j : Fin 3) (g : Choice) (k : Fin 3) :
    ‖(orientedSpin j g k : Op (Q E))‖ ≤ 1 :=
  mul_contract (mul_contract ((norm_star _).le.trans (gate_norm j g)) (norm_pauli k))
    (gate_norm j g)

theorem matches_oriented (j : Fin 3) (g : Choice) (k : Fin 3) :
    Matches (orientedSpin j g k : Op (Q E)) (orientedSpin j g k : Op (Q H)) := by
  rw [orientedSpin,orientedSpin,star_gate,star_gate]
  exact (((matches_rotation j).mul (matches_pulse g)).mul (matches_pauli k)).mul
    ((matches_pulse g).mul (matches_rotation j))

theorem dressed_sum (M : Bath E a) (j : Fin 3) (g : Choice) (t : ℝ) :
    dressed M j g t =
      ∑ k, (-Complex.I) • (orientedSpin j g k * lift (M.field k t)) := by
  rw [dressed,raw,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [component,mul_smul_comm,smul_mul_assoc,orientedSpin,
    ← mul_assoc, mul_assoc _ (lift _),← gate_lift]
  simp only [mul_assoc]

theorem dressed_place (M : Bath E a) (j : Fin 3) (g : Choice) (t : ℝ) (h : H) (v : Q E) :
    place h (dressed M j g t v) =
      (∑ k, coupling (M.field k t) (orientedSpin j g k)) (place h v) := by
  rw [dressed_sum,sum_apply,sum_apply,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [op_smul,map_smul,op_mul,coupling,op_smul,action_place,matches_oriented j g k h]

#print axioms matches_oriented
#print axioms dressed_place

end Register
end Spin
end QuantumLearning.Control
