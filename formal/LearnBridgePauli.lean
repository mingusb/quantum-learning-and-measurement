import LearnBridgeSpinDiag

/-!
# Pauli actions in the exposed two-dimensional factor
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Fin 4}

def X : Op (Q E) := join second first
def Y : Op (Q E) := join ((-Complex.I) • second) (Complex.I • first)
def Z : Op (Q E) := diag 1 (-1)

theorem fst_X (z : Q E) : (X z).fst = z.snd := rfl
theorem snd_X (z : Q E) : (X z).snd = z.fst := rfl
theorem fst_Y (z : Q E) : (Y z).fst = (-Complex.I) • z.snd := rfl
theorem snd_Y (z : Q E) : (Y z).snd = Complex.I • z.fst := rfl
theorem fst_Z (z : Q E) : (Z z).fst = z.fst := rfl
theorem snd_Z (z : Q E) : (Z z).snd = -z.snd := rfl

def pauli : Fin 3 → Op (Q E)
  | 0 => X
  | 1 => Y
  | 2 => Z

theorem pauli_square (j : Fin 3) : pauli j * pauli j = (1 : Op (Q E)) := by
  fin_cases j <;> apply op_ext <;> intro z <;>
    simp [pauli, fst_X, snd_X, fst_Y, snd_Y, fst_Z, snd_Z, smul_smul,
      Complex.I_mul_I]

theorem anticommute {i j : Fin 3} (h : i ≠ j) :
    pauli i * pauli j = -(pauli j * pauli i : Op (Q E)) := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    apply op_ext <;> intro z <;>
      simp [pauli, fst_X, snd_X, fst_Y, snd_Y, fst_Z, snd_Z]

theorem pauli_lift (j : Fin 3) (D : Op E) : pauli j * lift D = lift D * pauli j := by
  fin_cases j <;> apply op_ext <;> intro z <;>
    simp [pauli, lift_diag, fst_X, snd_X, fst_Y, snd_Y, fst_Z, snd_Z, fst_diag, snd_diag]

variable [CompleteSpace E]

theorem star_pauli (j : Fin 3) : star (pauli j : Op (Q E)) = pauli j := by
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  fin_cases j <;>
    simp [pauli, fst_X, snd_X, fst_Y, snd_Y, fst_Z, snd_Z, inner_smul_left,
      inner_smul_right, add_comm]

theorem norm_pauli (j : Fin 3) : ‖(pauli j : Op (Q E))‖ ≤ 1 := by
  apply iso_le
  rw [← ContinuousLinearMap.star_eq_adjoint, star_pauli, pauli_square]

#print axioms pauli_square
#print axioms anticommute
#print axioms norm_pauli

end QuantumLearning.Control.Spin
