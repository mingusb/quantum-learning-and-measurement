import LearnBridgeHamiltonian

/-!
# Physical conjugation, simultaneous for each bath
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

def gate (j : Fin 3) (g : Choice) : Op (Q E) := pulse g * rotate j

omit [CompleteSpace E] in
theorem gate_lift (j : Fin 3) (g : Choice) (D : Op E) :
    gate j g * lift D = lift D * gate j g := by
  rw [gate, mul_assoc, rotate_lift, ← mul_assoc, pulse_lift, mul_assoc]

theorem star_gate (j : Fin 3) (g : Choice) :
    star (gate j g : Op (Q E)) = rotate j * pulse g := by
  rw [gate, star_mul, star_pulse, star_rotate]

theorem gate_inverse (j : Fin 3) (g : Choice) :
    star (gate j g : Op (Q E)) * gate j g = 1 := by
  rw [star_gate, gate, ← mul_assoc, mul_assoc (rotate j), pulse_square, mul_one, rotate_square]

theorem inverse_gate (j : Fin 3) (g : Choice) :
    gate j g * star (gate j g : Op (Q E)) = 1 := by
  rw [star_gate, gate, ← mul_assoc, mul_assoc (pulse g), rotate_square, mul_one, pulse_square]

theorem gate_norm (j : Fin 3) (g : Choice) : ‖(gate j g : Op (Q E))‖ ≤ 1 := by
  apply iso_le
  rw [← ContinuousLinearMap.star_eq_adjoint, gate_inverse]

def dressed (M : Bath E a) (j : Fin 3) (g : Choice) (t : ℝ) :=
  star (gate j g) * raw M t * gate j g

theorem dressed_generator (M : Bath E a) (j : Fin 3) (g : Choice) :
    Generator (dressed M j g) (3*a) := by
  have h := raw_generator M
  constructor
  · have hc : Continuous (fun U : Op (Q E) => star (gate j g) * U * gate j g) := by fun_prop
    exact hc.comp_stronglyMeasurable h.measurable
  intro t
  rw [dressed, ← toEffect_apply]
  refine ((toEffect (gate j g)).le_opNorm (raw M t)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg (raw M t))
    (toEffect_norm (gate_norm (E := E) j g))).trans (h.limited t)

theorem dressed_skew (M : Bath E a) (j : Fin 3) (g : Choice) : Skew (dressed M j g) := by
  intro t
  rw [dressed, star_mul, star_mul, star_star, raw_skew M t, neg_mul, mul_neg, mul_assoc]

#print axioms gate_inverse
#print axioms inverse_gate
#print axioms dressed_generator
#print axioms dressed_skew

end QuantumLearning.Control.Spin
