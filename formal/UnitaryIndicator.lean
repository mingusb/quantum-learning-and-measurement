import UnitaryBound

/-!
# Orthogonal readout of arbitrary prescribed probability labels
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {p r h m : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
    {q : Fin h → ℝ} {R : Matrix (Fin r) (Fin h) ℝ} {G : Matrix (Fin h) (Fin p) ℝ}

def indicatorCov (q : Fin h → ℝ) : Matrix (Fin h) (Fin h) ℝ :=
  diagonal q - vecMulVec q q

def shift (q : Fin h → ℝ) (R : Matrix (Fin r) (Fin h) ℝ) (i : Fin r) (w : Fin h) :=
  R i w - ∑ j, R i j * q j

theorem shift_zero (hq : ∑ j, q j = 1) (R : Matrix (Fin r) (Fin h) ℝ) (i : Fin r) :
    ∑ j, q j * shift q R i j = 0 := by
  simp only [shift,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hq,one_mul]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem centered_basis (q : Fin h → ℝ) (R : Matrix (Fin r) (Fin h) ℝ)
    (i : Fin r) (w : Fin h) : (R * indicatorCov q) i w = q w * shift q R i w := by
  rw [indicatorCov,Matrix.mul_sub,Matrix.sub_apply,mul_diagonal,Matrix.mul_apply,shift]
  simp only [vecMulVec_apply,← mul_assoc,← Finset.sum_mul]
  ring

theorem centered_adjoint (q : Fin h → ℝ) (R : Matrix (Fin r) (Fin h) ℝ)
    (i : Fin r) (w : Fin h) : (indicatorCov q * Rᵀ) w i = q w * shift q R i w := by
  have he : (indicatorCov q)ᵀ = indicatorCov q := by simp [indicatorCov]
  rw [← centered_basis,← Matrix.transpose_apply (R * indicatorCov q),transpose_mul,he]

theorem shift_gram (hq : ∑ j, q j = 1) (hw : R * indicatorCov q * Rᵀ = 1)
    (i t : Fin r) : (∑ j, q j * shift q R i j * shift q R t j) = if i = t then 1 else 0 := by
  calc
    _ = ∑ j, q j * shift q R i j * (R t j - ∑ v, R t v * q v) := rfl
    _ = (R * indicatorCov q * Rᵀ) i t := by
      rw [Matrix.mul_apply]
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,shift_zero hq,zero_mul,
        sub_zero,centered_basis,transpose_apply]
    _ = _ := by rw [hw,Matrix.one_apply]

def outcomeRows (q : Fin h → ℝ) (R : Matrix (Fin r) (Fin h) ℝ) :
    Matrix (Fin h) (Direction r) ℝ :=
  Matrix.of fun w a => match a with
    | none => Real.sqrt (q w)
    | some i => Real.sqrt (q w) * shift q R i w

theorem rows_orthogonal (hn : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1)
    (hw : R * indicatorCov q * Rᵀ = 1) :
    (outcomeRows q R)ᵀ * outcomeRows q R = 1 := by
  ext a b
  rw [Matrix.mul_apply,Matrix.one_apply]
  cases a with
  | none =>
    cases b with
    | none => simpa [outcomeRows,← sq,fun j => Real.sq_sqrt (hn j)] using hq
    | some i => simpa [outcomeRows,← mul_assoc,← sq,fun j => Real.sq_sqrt (hn j)]
        using shift_zero hq R i
  | some i =>
    cases b with
    | none =>
      simp only [Matrix.transpose_apply,outcomeRows,Matrix.of_apply,reduceCtorEq,ite_false]
      refine Eq.trans ?_ (shift_zero hq R i)
      exact Finset.sum_congr rfl fun j _ => by
        rw [mul_right_comm,← sq,Real.sq_sqrt (hn j)]
    | some t =>
      simp only [Matrix.transpose_apply,outcomeRows,Matrix.of_apply,Option.some.injEq]
      refine Eq.trans ?_ (shift_gram hq hw i t)
      exact Finset.sum_congr rfl fun j _ => by
        rw [← mul_assoc,mul_right_comm (Real.sqrt _),← sq,Real.sq_sqrt (hn j)]

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.rows_orthogonal
#print axioms Phase.UnitaryMemory.shift_gram

