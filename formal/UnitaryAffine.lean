import UnitaryJet

/-!
# Reporting arbitrary linear combinations of the coordinate estimates
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

variable {P : (Fin p → ℝ) → H → ℝ} {T : Fin r → H → ℝ}
  {V : Matrix (Fin r) (Fin r) ℝ}

def mix (M : Matrix (Fin h) (Fin r) ℝ) (T : Fin r → H → ℝ) (u : Fin h) (w : H) :=
  ∑ j, M u j * T j w

theorem mix_mean (P : H → ℝ) (T : Fin r → H → ℝ) (M : Matrix (Fin h) (Fin r) ℝ) (u : Fin h) :
    ∑ w, P w * mix M T u w = ∑ j, M u j * ∑ w, P w * T j w := by
  simp only [mix,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => mul_left_comm _ _ _

theorem Estimates.transform {G : Matrix (Fin r) (Fin p) ℝ} (he : Estimates P T G V)
    (M : Matrix (Fin h) (Fin r) ℝ) :
    Estimates P (mix M T) (M * G) (M * V * Mᵀ) := by
  constructor
  · intro u
    rw [mix_mean]
    simp [he.centered]
  · intro u v
    rw [mix_mean (fun w => P 0 w * Phase.UnitaryMemory.mix M T u w) T M v]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [transpose_apply,mul_comm (M v j),Matrix.mul_apply]
    congr 1
    simp only [Phase.UnitaryMemory.mix,Finset.mul_sum,Finset.sum_mul,← he.covariance]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => by ring
  intro u i
  simp_rw [mix_mean,Matrix.mul_apply]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (he.response j i).const_mul (M u j)

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.Estimates.transform

