import OrderHarmonic

/-!
# Equality of the full record implies equality of the computed Fisher information
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

open Metrology
variable {Ω : Type} {E D : Ω → CM}

theorem phase_entry (i j : Ix) :
    HasDerivAt (fun x : ℝ => state3 (phasePath x) (phasePath x) (phasePath x) i j)
      (phaseDerivative i j) 0 := by
  simp_rw [product_phase]
  have h := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I).mul_const
    ((weight i:ℂ)-weight j)).cexp.const_mul (phaseState i j)
  convert h using 1
  rw [phaseDerivative, Matrix.smul_apply,smul_eq_mul,toC_apply,← phase_commutator,
    Matrix.sub_apply,diagonal_mul,mul_diagonal,phaseState,toC_apply]
  simp
  ring

theorem probability_derivative (F : CM) :
    HasDerivAt (fun x : ℝ => eval3 F (phasePath x) (phasePath x) (phasePath x))
      ((F*phaseDerivative).trace) 0 := by
  simp only [eval3,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (phase_entry j i).const_mul (F i j)

theorem simulation_fisher [Fintype Ω] (h : Simulates E D) :
    oneFisher D phaseState phaseDerivative = oneFisher E phaseState phaseDerivative := by
  apply Finset.sum_congr rfl
  intro i _
  have h₀ := h i (phasePath 0)
  rw [eval3,eval3,phase_origin] at h₀
  have h₁ := probability_derivative (D i)
  simp_rw [h i] at h₁
  have h₂ := h₁.unique (probability_derivative (E i))
  simp only [rp,h₀,h₂]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.phase_entry
#print axioms Phase.ThreeCalls.probability_derivative
#print axioms Phase.ThreeCalls.simulation_fisher

