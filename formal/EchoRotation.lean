import EchoDistance

/-!
# A unitary two-phase test from an optimal effect
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory



open QuantumLearning.Block.Lower
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y E F : Mat ι}

def rootShift (t : ℝ) : ℂ := ⟨Real.sqrt (1-t^2),t⟩

theorem root_unit {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : star (rootShift t) * rootShift t = 1 := by
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_apply]
  simp only [rootShift,← sq,Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith)]
  simp

def turnTest (E : Mat ι) (t : ℝ) : Mat ι :=
  rootShift t • E + star (rootShift t) • (1-E)

theorem turn_unit {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (he : IsStarProjection E) :
    (turnTest E t)ᴴ * turnTest E t = 1 := by
  have he1 : Eᴴ = E := he.isSelfAdjoint.star_eq
  have he2 : E * E = E := he.isIdempotentElem
  have he3 : (1-E)*E = 0 := by rw [sub_mul,one_mul,he2,sub_self]
  have he4 : E*(1-E) = 0 := by rw [mul_sub,mul_one,he2,sub_self]
  have he5 : (1-E)*(1-E) = 1-E := by rw [mul_sub,mul_one,he3,sub_zero]
  have hr := root_unit ht hu
  have hr' := (mul_comm (rootShift t) (star (rootShift t))).trans hr
  simp only [turnTest,conjTranspose_add,conjTranspose_smul,he1,conjTranspose_sub,
    conjTranspose_one,star_star,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    he2,he3,he4,he5,smul_zero,smul_smul,hr,hr',one_smul,add_zero,zero_add,add_sub_cancel]

theorem turn_eval {t : ℝ} (he : E.PosSemidef) (hx : X.PosSemidef) (tx : X.trace = 1) :
    (turnTest E t * X).trace = (Real.sqrt (1-t^2):ℂ) +
      ((t * (2 * rp X E - 1) : ℝ):ℂ) * Complex.I := by
  have h0 : (E * X).trace = (rp X E : ℂ) := by rw [rp_comm,trace_re_eq he hx]
  rw [turnTest,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul,sub_mul,one_mul,trace_sub,h0,tx,
    smul_eq_mul,smul_eq_mul]
  apply Complex.ext <;> simp [rootShift,Complex.mul_re,Complex.mul_im] <;> ring

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.turn_unit
#print axioms Phase.UnitaryMemory.turn_eval

