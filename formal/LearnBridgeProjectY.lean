import LearnBridgeSpinSampling

/-!
# The two Y measurement amplitudes and their exact normalization
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

def y (sign : Bool) (v : Q E) :=
  halfRoot • (v.fst + (if sign then -Complex.I else Complex.I) • v.snd)

omit [CompleteSpace E] in
theorem y_plus (v : Q E) (D : Op E) :
    expect (y true v) D =
      (2:ℂ)⁻¹ * (expect v.fst D + expect v.snd D + expect v (Y * lift D)) := by
  simp only [expect_apply, y, ite_true, map_smul, map_add, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, map_neg, Complex.conj_I, show conj halfRoot = halfRoot from
      halfRoot_real, inner_apply, op_mul, fst_Y, snd_Y, lift_diag, fst_diag, snd_diag]
  ring_nf
  rw [show halfRoot^2 = (2:ℂ)⁻¹ by rw [sq,halfRoot_sq],Complex.I_sq]
  ring

omit [CompleteSpace E] in
theorem y_minus (v : Q E) (D : Op E) :
    expect (y false v) D =
      (2:ℂ)⁻¹ * (expect v.fst D + expect v.snd D - expect v (Y * lift D)) := by
  simp only [expect_apply, y, Bool.false_eq_true, ite_false, map_smul, map_add, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, Complex.conj_I,
    show conj halfRoot = halfRoot from halfRoot_real, inner_apply, op_mul, fst_Y, snd_Y,
    lift_diag, fst_diag, snd_diag]
  ring_nf
  rw [show halfRoot^2 = (2:ℂ)⁻¹ by rw [sq,halfRoot_sq],Complex.I_sq]
  ring

omit [CompleteSpace E] in
theorem y_normalized (v : Q E) : ‖y true v‖^2 + ‖y false v‖^2 = ‖v‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have he : expect (y true v) 1 + expect (y false v) 1 = expect v.fst 1 + expect v.snd 1 := by
    rw [y_plus,y_minus]
    ring
  simp only [expect_one] at he
  exact_mod_cast he

omit [CompleteSpace E] in
theorem y_signed_expect (v : Q E) (D : Op E) :
    expect (y true v) D - expect (y false v) D = expect v (Y * lift D) := by
  rw [y_plus,y_minus]
  ring

#print axioms y_normalized
#print axioms y_signed_expect

end QuantumLearning.Control.Spin
