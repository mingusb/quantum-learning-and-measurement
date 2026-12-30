import LearnBridgeAxis

/-!
# Orthogonality of the Pauli sign columns and the synthesis probabilities
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Fin 4}

abbrev Choice := Option (Fin 3)

def signs (g : Choice) (k : Fin 3) : ℝ :=
  match g with
  | none => 1
  | some i => if i = k then 1 else -1

def pulse (g : Choice) : Op (Q E) :=
  match g with
  | none => 1
  | some i => pauli i

theorem pulse_square (g : Choice) : pulse g * pulse g = (1 : Op (Q E)) := by
  cases g with
  | none => exact one_mul _
  | some i => exact pauli_square i

theorem pulse_pauli (g : Choice) (j : Fin 3) :
    pulse g * pauli j * pulse g = signs g j • (pauli j : Op (Q E)) := by
  cases g with
  | none => simp [pulse, signs]
  | some i =>
    by_cases h : i = j
    · subst i
      simp [pulse, signs, pauli_square]
    simp only [pulse, signs, ite_eq_right h, neg_one_smul, anticommute h, neg_mul, mul_assoc,
      pauli_square, mul_one]

theorem pulse_lift (g : Choice) (D : Op E) : pulse g * lift D = lift D * pulse g := by
  cases g
  · simp [pulse]
  exact pauli_lift _ _

def density (j : Fin 3) (x : ℝ) (g : Choice) := (1 + x * signs g j) / 4

theorem density_nonneg (j : Fin 3) (hx : |x| ≤ 1) (g : Choice) : 0 ≤ density j x g := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  cases g
  · simp [density, signs]
    linarith
  simp only [density, signs]
  split <;> linarith

theorem total (j : Fin 3) (x : ℝ) : ∑ g, density j x g = 1 := by
  fin_cases j <;> norm_num [density, signs, Fintype.sum_option, Fin.sum_univ_succ] <;> ring

theorem isolate (j k : Fin 3) (x : ℝ) :
    ∑ g, density j x g * signs g k = if k = j then x else 0 := by
  fin_cases j <;> fin_cases k <;>
    norm_num [density, signs, Fintype.sum_option, Fin.sum_univ_succ] <;> ring

def lottery (j : Fin 3) (hx : |x| ≤ 1) : Lottery Choice :=
  ⟨density j x, density_nonneg j hx, total j x⟩

variable [CompleteSpace E]

theorem star_pulse (g : Choice) : star (pulse g : Op (Q E)) = pulse g := by
  cases g
  · exact star_one _
  exact star_pauli _

#print axioms pulse_pauli
#print axioms total
#print axioms isolate

end QuantumLearning.Control.Spin
