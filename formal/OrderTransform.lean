import OrderRelabel

/-!
# Preserving all outcome probabilities, including their complex trace convention
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

theorem state_turn (x y z : ℂ) : rotate (state3 x y z) = state3 z x y := by
  ext i j
  obtain ⟨a,b,c,_⟩ := bits i
  obtain ⟨d,e,f,_⟩ := bits j
  simp only [rotate,state3,Matrix.of_apply,submatrix_apply,a,b,c,d,e,f]
  ring

theorem state_swap (x y z : ℂ) : exchange (state3 x y z) = state3 y x z := by
  ext i j
  obtain ⟨_,_,_,a,b,c,_⟩ := bits i
  obtain ⟨_,_,_,d,e,f,_⟩ := bits j
  simp only [exchange,state3,Matrix.of_apply,submatrix_apply,a,b,c,d,e,f]
  ring

theorem state_flip (x y z : ℂ) : reflect (state3 x y z) = state3 x y z := by
  ext i j
  obtain ⟨_,_,_,_,_,_,a,b,c,_⟩ := bits i
  obtain ⟨_,_,_,_,_,_,d,e,f,_⟩ := bits j
  simp only [reflect,state3,Matrix.of_apply,submatrix_apply,transpose_apply,
    a,b,c,d,e,f,← on_support,reverse_code]

def eval3 (F : CM) (x y z : ℂ) := (F*state3 x y z).trace

theorem normal_iff (F : CM) : Normal F ↔ ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
    eval3 F x y z = 1 := by simp only [Normal,eval3,ev_trace]

theorem eval_turn (F : CM) (x y z : ℂ) : eval3 (rotate F) x y z = eval3 F y z x := by
  rw [eval3,eval3,← state_turn y z x]
  exact trace_permute F _ cycleIx

theorem eval_swap (F : CM) (x y z : ℂ) : eval3 (exchange F) x y z = eval3 F y x z := by
  rw [eval3,eval3,← state_swap y x z]
  exact trace_permute F _ swapIx

theorem eval_flip (F : CM) (x y z : ℂ) : eval3 (reflect F) x y z = eval3 F x y z := by
  unfold eval3
  simpa only [state_flip] using trace_reflect F (state3 x y z)

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.state_turn
#print axioms Phase.ThreeCalls.state_swap
#print axioms Phase.ThreeCalls.state_flip
#print axioms Phase.ThreeCalls.normal_iff
#print axioms Phase.ThreeCalls.eval_turn
#print axioms Phase.ThreeCalls.eval_swap
#print axioms Phase.ThreeCalls.eval_flip

