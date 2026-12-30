import ResetBridgeReuseFixed
open Matrix Finset
open scoped Matrix

noncomputable section
namespace QuantumLearning.Reset.Reuse.Design

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {B : Matrix ι ι ℝ} {x y H : ι → ℝ} {v : κ → ι → ℝ}

def leverage (B : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  y ⬝ᵥ B⁻¹ *ᵥ y

theorem exchange (hB : B.IsSymm) (h : 0 < B.det) (x y : ι → ℝ) :
    (B + vecMulVec y y - vecMulVec x x).det = B.det *
      ((1 - leverage B x) * (1 + leverage B y) + (x ⬝ᵥ B⁻¹ *ᵥ y) ^ 2) := by
  let U : Matrix ι (Fin 2) ℝ := of fun i j => ![y i, x i] j
  let V : Matrix (Fin 2) ι ℝ := of ![y, -x]
  have huv : B + vecMulVec y y - vecMulVec x x = B * (1 + (B⁻¹ * U) * V) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left B U (isUnit_iff_ne_zero.mpr h.ne')]
    ext i j
    simp [U, V, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_two]
    ring
  have he (i j : Fin 2) :
      (V * (B⁻¹ * U)) i j = ![y, -x] i ⬝ᵥ B⁻¹ *ᵥ (![y,x] j) := by
    fin_cases j <;> rfl
  rw [huv, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  simp only [Matrix.add_apply, he, Matrix.one_apply, Fin.zero_eq_one_iff, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_dotProduct, leverage]
  rw [hB.inv.dotProduct_mulVec_comm (x := y) (y := x)]
  congr 1
  norm_num
  ring

end QuantumLearning.Reset.Reuse.Design

#print axioms QuantumLearning.Reset.Reuse.Design.exchange
