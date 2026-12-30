import FisherSigned
import Mathlib.Tactic.Module

/-!
# Hermitian changes of amplitude and tester phases
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

def twist (U W : Matrix n k ℂ) (h : Mat k) := W + Complex.I • (U*h)

def privateState (U : Matrix n k ℂ) (F : Mat n) := Uᴴ * F * U

def ampSq (F : Mat n) (A : Matrix n k ℂ) := rp F (A*Aᴴ)

def amp (F : Mat n) (A : Matrix n k ℂ) := Real.sqrt (ampSq F A)

omit [Fintype n] [DecidableEq n] [DecidableEq k] in
theorem twist_tangent (U W : Matrix n k ℂ) {h : Mat k} (he : h.IsHermitian) :
    twist U W h * Uᴴ + U * (twist U W h)ᴴ = W*Uᴴ+U*Wᴴ := by
  simp only [twist,conjTranspose_add,conjTranspose_smul,conjTranspose_mul,he.eq,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,Complex.star_def,
    Complex.conj_I,Matrix.mul_assoc]
  rw [neg_smul]
  abel

omit [DecidableEq n] [DecidableEq k] in
theorem twist_tag (U W : Matrix n k ℂ) {h : Mat k} (he : h.IsHermitian) (F : Mat n) :
    tag U (twist U W h) F = tag U W F - rp (privateState U F) h := by
  simp only [twist,tag,conjTranspose_add,conjTranspose_smul,conjTranspose_mul,he.eq,
    Matrix.add_mul, Matrix.smul_mul, Complex.star_def, Complex.conj_I, trace_add,trace_smul,
    smul_eq_mul,neg_mul,Complex.add_im,Complex.neg_im,Complex.I_mul_im]
  rw [privateState,rp,trace_mul_cycle _ _ h, Matrix.mul_assoc h, Matrix.mul_assoc h,
    Matrix.mul_assoc Uᴴ]
  ring

omit [DecidableEq n] [DecidableEq k] in
theorem ampSq_re (F : Mat n) (A : Matrix n k ℂ) :
    ampSq F A = (Aᴴ*F*A).trace.re := by
  rw [ampSq,rp,← Matrix.mul_assoc,trace_mul_cycle]

omit [DecidableEq n] [DecidableEq k] in
theorem ampSq_pos (hf : F.PosSemidef) (W : Matrix n k ℂ) : 0 ≤ ampSq F W :=
  rp_nonneg hf (posSemidef_self_mul_conjTranspose _)

omit [DecidableEq n] [DecidableEq k] in
theorem amp_sq (hf : F.PosSemidef) (W : Matrix n k ℂ) :
    amp F W ^ 2 = ampSq F W := Real.sq_sqrt (ampSq_pos hf W)

omit [DecidableEq k] in
theorem privateState_trace (hx : proc V (U*Uᴴ)) (hf : tester V F) :
    (privateState U F).trace = 1 := by
  rw [privateState,trace_mul_cycle, hf.2 _ hx]

omit [Fintype k] [DecidableEq n] [DecidableEq k] in
theorem privateState_add (U : Matrix n k ℂ) (F G : Mat n) (p q : ℝ) :
    privateState U (p • F+q • G) = p • privateState U F+q • privateState U G := by
  simp only [privateState, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul]

omit [Fintype k] [DecidableEq n] [DecidableEq k] in
theorem privateState_sub (U : Matrix n k ℂ) (F G : Mat n) (p q : ℝ) :
    privateState U (p • F-q • G) = p • privateState U F-q • privateState U G := by
  simp only [privateState, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul]

theorem twist_center (hx : proc V (U*Uᴴ)) (hf : tester V F) (t : ℝ) :
    ampSq F (twist U W (t • 1)) = ampSq F W - 2*t*tag U W F + t^2 := by
  have htr : (Uᴴ * F * U).trace = 1 := privateState_trace hx hf
  have hij : (Uᴴ * F * W).trace = conj (Wᴴ * F * U).trace := by
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      hf.1.isHermitian.eq,conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [ampSq_re,ampSq_re]
  simp only [twist,tag,Matrix.mul_smul,Matrix.mul_one,conjTranspose_add,conjTranspose_smul,
    Complex.star_def,Complex.conj_I,star_trivial,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_add,trace_add,trace_smul,htr,hij,smul_eq_mul]
  simp
  ring

end Phase.Metrology

#print axioms Phase.Metrology.twist_tangent
#print axioms Phase.Metrology.twist_tag
#print axioms Phase.Metrology.twist_center

