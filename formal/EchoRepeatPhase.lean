import EchoPowers

/-!
# Amplification of a small change of a complex expectation
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory



theorem phase_difference {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ (n:ℝ)*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : ‖x^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    rw [show x^(n+1)-y^(n+1) = x^n*(x-y)+(x^n-y^n)*y by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*‖x-y‖)]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hp)
      ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ih)

theorem phase_error {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n - (n:ℂ)*(x-y)*y^(n-1)‖ ≤ ((n:ℝ)*‖x-y‖)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x^(n+1)-y^(n+1)-((n+1:ℕ):ℂ)*(x-y)*y^(n+1-1) =
        (x^n-y^n)*(x-y)+(x^n-y^n-(n:ℂ)*(x-y)*y^(n-1))*y := by
      cases n <;> push_cast <;> ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Nat.cast_succ]
    refine (add_le_add (mul_le_mul_of_nonneg_right (phase_difference hx hy n) (norm_nonneg _))
      ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ih)).trans ?_
    nlinarith only [sq_nonneg ‖x-y‖,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg ‖x-y‖)]

theorem phase_carry {x y : ℂ} {n : ℕ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h1 : 15/16 ≤ ‖y‖^(n-1)) (h2 : (n:ℝ)*‖x-y‖ ≤ 1/2) :
    7/16*((n:ℝ)*‖x-y‖) ≤ ‖x^n-y^n‖ := by
  have h := (norm_sub_norm_le ((n:ℂ)*(x-y)*y^(n-1)) (x^n-y^n))
  have hph := phase_error hx hy n
  rw [norm_sub_rev (x^n-y^n)] at hph
  have he := h.trans hph
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast] at he
  have hx' : 0 ≤ (n:ℝ)*‖x-y‖ := by positivity
  nlinarith only [he,mul_le_mul_of_nonneg_left h1 hx',mul_le_mul_of_nonneg_left h2 hx']

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.phase_error
#print axioms Phase.UnitaryMemory.phase_carry

