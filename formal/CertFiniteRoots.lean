import CertLowerDesign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Four phases and the independent coordinate rotations
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


abbrev Colour := Fin 4
abbrev Draw (D : Type) := D → Colour

def phase (j : Colour) : ℂ := ![1,Complex.I,-1,-Complex.I] j

theorem phase_norm (j : Colour) : ‖phase j‖ = 1 := by
  fin_cases j <;> simp [phase]

theorem phase_unit (j : Colour) : phase j * conj (phase j) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm]; norm_num

theorem phase_next (j : Colour) : phase (j+1) = Complex.I * phase j := by
  have h1 : (1:Colour)+1=2 := rfl
  have h2 : (2:Colour)+1=3 := rfl
  have h3 : (3:Colour)+1=0 := rfl
  fin_cases j <;> norm_num [phase,h1,h2,h3,Complex.I_mul_I]

variable {D : Type} [DecidableEq D]

def turn (i : D) : Equiv.Perm (Draw D) :=
  Equiv.piCongrRight (β₁ := fun _ : D => Colour) (β₂ := fun _ : D => Colour)
    (fun j => if j = i then Equiv.addRight 1 else Equiv.refl _)

theorem turn_at (i : D) (x : Draw D) : phase (turn i x i) = Complex.I * phase (x i) := by
  simp [turn,Pi.map,phase_next]

theorem turn_off {i j : D} (h : j ≠ i) (x : Draw D) :
    phase (turn i x j) = phase (x j) := by
  simp [turn,Pi.map,h]

variable [Fintype D]

theorem cancel_turn (f : Draw D → ℂ) {c : ℂ} (hc : c ≠ 1) (i : D)
    (h : ∀ x, f (turn i x) = c * f x) : ∑ x, f x = 0 := by
  have he := Equiv.sum_comp (turn i) f
  simp only [h,← Finset.mul_sum] at he
  apply (mul_eq_zero.mp (show (c-1) * ∑ x, f x = 0 by rw [sub_mul,he,one_mul,sub_self])).resolve_left
  exact sub_ne_zero.mpr hc

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.phase_norm
#print axioms Phase.Certification.Finite.phase_unit
#print axioms Phase.Certification.Finite.phase_next
#print axioms Phase.Certification.Finite.turn_at
#print axioms Phase.Certification.Finite.turn_off
#print axioms Phase.Certification.Finite.cancel_turn

