import ResetBridgeDesignExchange
open Matrix Finset
open scoped Matrix

noncomputable section
namespace QuantumLearning.Reset.Reuse.Design

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {B : Matrix ι ι ℝ} {x y H : ι → ℝ} {v : κ → ι → ℝ}

def information (v : κ → ι → ℝ) : Matrix ι ι ℝ := ∑ i, vecMulVec (v i) (v i)

omit [Fintype ι] [DecidableEq ι] in
theorem symm (v : κ → ι → ℝ) : (information v).IsSymm := by
  simp only [information, IsSymm, Matrix.transpose_sum, transpose_vecMulVec]

omit [DecidableEq ι] in
theorem quadratic (v : κ → ι → ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ (information v) *ᵥ y = ∑ i, (v i ⬝ᵥ x) * (v i ⬝ᵥ y) := by
  simp only [information, Matrix.sum_mulVec, dotProduct_sum, vecMulVec_mulVec, dotProduct_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm (v i) x]; rfl

omit [DecidableEq ι] in
theorem energy (v : κ → ι → ℝ) (H : ι → ℝ) :
    H ⬝ᵥ (information v) *ᵥ H = ∑ i, (v i ⬝ᵥ H) ^ 2 := by
  simp only [quadratic, sq]

omit [Fintype ι] [DecidableEq ι] in
theorem replace [DecidableEq κ] (v : κ → ι → ℝ) (i : κ) (y : ι → ℝ) :
    information (Function.update v i y) =
      information v + vecMulVec y y - vecMulVec (v i) (v i) := by
  unfold information
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => vecMulVec (v j) (v j))
      (mem_univ i), Function.update_self]
  have he (j : κ) (hj : j ∈ univ.erase i) : Function.update v i y j = v j :=
    Function.update_of_ne (mem_erase.mp hj).1 _ _
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun z => vecMulVec z z) (he j hj))]
  abel

theorem trace_leverage (h : 0 < (information v).det) :
    ∑ i, leverage (information v) (v i) = Fintype.card ι := by
  rw [← Matrix.trace_one, ← Matrix.nonsing_inv_mul (information v) (isUnit_iff_ne_zero.mpr h.ne')]
  unfold leverage information
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem resolve (h : 0 < (information v).det) (y : ι → ℝ) :
    information v *ᵥ ((information v)⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.ne'), one_mulVec]

theorem sum_mixed (h : 0 < (information v).det) (y : ι → ℝ) :
    ∑ i, (v i ⬝ᵥ (information v)⁻¹ *ᵥ y) ^ 2 = leverage (information v) y := by
  rw [← energy, resolve h, dotProduct_comm]
  rfl

end QuantumLearning.Reset.Reuse.Design

#print axioms QuantumLearning.Reset.Reuse.Design.trace_leverage
#print axioms QuantumLearning.Reset.Reuse.Design.sum_mixed
