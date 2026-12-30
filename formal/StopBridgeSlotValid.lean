import StopBridgeSlotCP
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

def marginal (B A : Type) [Fintype B] : Operation (B × A) A where
  toFun X := Matrix.of fun i j => ∑ b, X (b,j) (b,i)
  map_add' X Y := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' c X := by ext i j; simp [Finset.mul_sum]

omit [DecidableEq A] [Fintype A] [DecidableEq B] in
theorem marginal_apply (X : Mat (B × A)) (i j : A) :
    marginal B A X i j = ∑ b, X (b,j) (b,i) := rfl

omit [DecidableEq A] [Fintype A] [DecidableEq B] [DecidableEq ι] in
theorem marginal_operator (P : ι → Matrix B A ℂ) :
    marginal B A (operator P) = ∑ i, (P i)ᴴ * P i := by
  ext i j
  simp only [marginal_apply,operator_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq ι] in
theorem marginal_reduced (P : Matrix (B × ι) A ℂ) :
    marginal B A (reduced P) = Pᴴ * P :=
  (marginal_operator (split P)).trans (split_gram P)

theorem valid_iff (X : Mat (B × A)) :
    Valid X ↔ X.PosSemidef ∧ marginal B A X = 1 := by
  constructor
  · rintro ⟨ι,_,P,hp,rfl⟩
    exact ⟨Matrix.posSemidef_sum _ (fun _ _ => Matrix.posSemidef_vecMulVec_self_star _),
      (marginal_operator P).trans hp⟩
  rintro ⟨hx,he⟩
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hx.nonneg
  rw [Matrix.star_eq_conjTranspose] at hM
  let P := fun i : B × A => Matrix.of fun b a => M (b,a) i
  have hp : operator P = X := by
    ext i j
    rw [hM,operator_apply,Matrix.mul_apply]
    rfl
  exact ⟨_,inferInstance,P,by rw [← marginal_operator,hp,he],hp⟩

#print axioms marginal_operator
#print axioms marginal_reduced
#print axioms valid_iff
end Phase.Radius.Slot
