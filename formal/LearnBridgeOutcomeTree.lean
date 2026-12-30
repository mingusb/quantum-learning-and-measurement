import LearnBridgeProjectY

/-!
# Updating the encoded statistic under preparation, discard and signed measurement
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
variable {imag : Bool} {z : ℂ} {D D' : Op E} {H : Op (Q E)}
  {h k : E → ℝ} {g' : Q E → ℝ}

omit [CompleteSpace E] in
theorem Encodes.discard (hh : Encodes imag z D h) :
    Encodes imag z (lift D) (fun v => h v.fst + h v.snd) := by
  intro v
  have he : expect v (lift D) = expect v.fst D + expect v.snd D := rfl
  rw [he, mul_add z, map_add, ← hh, ← hh, WithLp.prod_norm_sq_eq_of_L2]
  ring

omit [CompleteSpace E] in
theorem Encodes.project (hh : Encodes imag z D h) (hk : Encodes imag (-z) D k) :
    Encodes imag z (Y * lift D) (fun v => h (y true v) + k (y false v)) := by
  intro v
  have he : expect v (Y * lift D) =
      expect (y true v) D + -expect (y false v) D := (y_signed_expect _ _).symm
  rw [he, mul_add z, mul_neg, ← neg_mul, map_add, ← hh, ← hk, ← y_normalized]
  ring

theorem pull_exp (P : E →L[ℂ] Q E) (v : E) (H : Op (Q E)) :
    expect v (pull P H) = expect (P v) H := by
  rw [expect_apply, pull_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem Encodes.input {P : E →L[ℂ] Q E} (hh : Encodes imag z H g')
    (hp : pull P 1 = 1) :
    Encodes imag z (pull P H) (fun v => g' (P v)) := by
  intro v
  have he := pull_exp P v 1
  rw [hp, expect_one, expect_one] at he
  have hs : ‖v‖^2 = ‖P v‖^2 := by exact_mod_cast he
  rw [pull_exp, ← hh, hs]

theorem prepZ_normal : pull (prepZ : E →L[ℂ] Q E) 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pull_apply, prepZ_adjoint]
  rfl

theorem prepX_normal : pull (prepX : E →L[ℂ] Q E) 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pull_apply, prepX_adjoint, op_one, (prepX_apply v).1, (prepX_apply v).2, ← smul_add,
    smul_smul, halfRoot_sq, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rfl

#print axioms Encodes.project
#print axioms Encodes.input
#print axioms prepX_normal

end QuantumLearning.Control.Spin
