import StopBridgeCentralTrace

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
namespace Queries

variable {H : Fin p → Mat n} {Θ Ψ : Operation n n} {X R : Mat n}

def transposeMap (n : Type) : Operation n n :=
  (Matrix.transposeLinearEquiv n n ℂ ℂ).toLinearMap

def flipOp (n : Type) [DecidableEq n] : Mat (n × n) := choi (transposeMap n)
def bell (n : Type) [DecidableEq n] : Mat (n × n) := choi LinearMap.id

omit [Fintype n] [DecidableEq n] in
theorem transpose_apply (X : Mat n) : transposeMap n X = Xᵀ := rfl

omit [Fintype n] in
theorem flip_apply (i j : n × n) : flipOp n i j = if j = i.swap then 1 else 0 := by
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  simp [flipOp,choi,transpose_apply,Matrix.single_apply,eq_comm,and_comm]

omit [Fintype n] in
theorem bell_apply (i j : n × n) :
    bell n i j = if i.1 = i.2 ∧ j.1 = j.2 then 1 else 0 := by
  simp [bell,choi,Matrix.single_apply]

omit [Fintype n] in
theorem flip_hermitian : (flipOp n).IsHermitian := by
  show (flipOp n)ᴴ = flipOp n
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [flip_apply,eq_comm,and_comm]

omit [Fintype n] in
theorem bell_hermitian : (bell n).IsHermitian := by
  show (bell n)ᴴ = bell n
  ext i j
  simp [bell_apply,and_comm]

theorem flip_mul (X : Mat (n × n)) (i j : n × n) :
    (flipOp n * X) i j = X i.swap j := by
  simp [Matrix.mul_apply,flip_apply]

theorem flip_square : flipOp n * flipOp n = 1 := by
  ext i j
  simp [flip_mul,flip_apply,Matrix.one_apply,eq_comm]

theorem bell_square : bell n * bell n = (Fintype.card n : ℂ) • bell n := by
  ext i j
  by_cases hi : i.1 = i.2
  · by_cases hj : j.1 = j.2 <;>
      simp [Matrix.mul_apply,bell_apply,Fintype.sum_prod_type,hi,hj]
  simp [Matrix.mul_apply,bell_apply,hi]

theorem flip_trace : (flipOp n).trace = (Fintype.card n : ℂ) := by
  rw [Matrix.trace,Fintype.sum_prod_type]
  simp [flip_apply,eq_comm]

theorem bell_trace : (bell n).trace = (Fintype.card n : ℂ) := by
  rw [Matrix.trace,Fintype.sum_prod_type]
  simp [bell_apply]

theorem flip_marginal (R : Mat n) :
    (flipOp n * (Rᵀ ⊗ₖ (1 : Mat n))).trace = R.trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,flip_mul,kroneckerMap,Matrix.one_apply]

theorem bell_marginal (R : Mat n) :
    (bell n * (Rᵀ ⊗ₖ (1 : Mat n))).trace = R.trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,Matrix.mul_apply,bell_apply,kroneckerMap,
    Matrix.one_apply,ite_and]

#print axioms flip_square
#print axioms bell_square
#print axioms flip_marginal
#print axioms bell_marginal
end Queries
end Phase.Operations
