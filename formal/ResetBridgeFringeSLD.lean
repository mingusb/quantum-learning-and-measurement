import ResetBridgeFringePOVM

/-!
# Symmetric logarithmic derivative on the open disk
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}


def observable (g : ℂ) (c : ℝ) : Mat Q :=
  !![-(c : ℂ),g;conj g,-(c : ℂ)]

def sld (z u : ℂ) := observable (normal z u) (correction z u)

theorem observable_hermitian (g : ℂ) (c : ℝ) : (observable g c).IsHermitian := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [observable]

theorem observable_identity (g z : ℂ) :
    observable g (g*z).re * state z + state z * observable g (g*z).re =
    (2:ℝ) • differential (conj g - ((g*z).re : ℂ)*z) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [observable,state,differential,correlation,Matrix.mul_apply,
      Fin.sum_univ_two,Complex.real_smul] <;> ring

theorem sld_equation (hz : ‖z‖ < 1) (u : ℂ) :
    sld z u * state z + state z * sld z u = (2:ℝ) • differential u := by
  have h := observable_identity (normal z u) z
  have he : conj (normal z u) - (correction z u : ℂ)*z = u := by
    simp [normal]
  rw [correction_eq hz,he] at h
  exact h

theorem sld_value (z u : ℂ) : rp (sld z u) (differential u) = value z u := by
  rw [sld,state_velocity (observable_hermitian _ _)]
  exact aligned _ _

theorem sld_square (hz : ‖z‖ < 1) (u : ℂ) :
    rp (sld z u * sld z u) (state z) = value z u := by
  let L := sld z u
  have h := congrArg (rp L) (sld_equation hz u)
  rw [rp_add,rp_smul,sld_value] at h
  have he : rp L (state z * L) = rp (L*L) (state z) := by
    rw [rp,rp,trace_mul_comm,Matrix.mul_assoc,trace_mul_comm]
  change rp L (L * state z) + rp L (state z * L) = _ at h
  rw [he,show rp L (L*state z) = rp (L*L) (state z) by rw [rp,rp,Matrix.mul_assoc]] at h
  exact (by linarith only [h] : rp (L*L) (state z) = value z u)

end QuantumLearning.GuardedPhase.Fringe

#print axioms QuantumLearning.GuardedPhase.Fringe.sld_equation
#print axioms QuantumLearning.GuardedPhase.Fringe.sld_square
