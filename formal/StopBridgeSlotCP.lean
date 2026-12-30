import StopBridgeSlotKraus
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

def beside (F : Operation A B) (X : Mat (R × A)) : Mat (R × B) :=
  Matrix.of fun i j => F (X.submatrix (fun a => (i.1,a)) (fun a => (j.1,a))) i.2 j.2

def Complete (F : Operation A B) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Mat (R × A)),
    X.PosSemidef → (beside F X).PosSemidef

omit [DecidableEq A] [DecidableEq B] [Fintype B] [DecidableEq ι] in
theorem beside_kraus (P : ι → Matrix B A ℂ) (X : Mat (R × A)) :
    beside (applyK P) X = applyK (fun i => (1:Mat R) ⊗ₖ P i) X := by
  ext i j
  simp [beside,applyK_eval,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply]

omit [Fintype A] [Fintype B] [DecidableEq B] in
theorem beside_bell (F : Operation A B) :
    beside F (choiOp (1:Mat A)) = choi F := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [beside,Matrix.of_apply,choi,Matrix.of_apply]
  apply congrArg (fun X => F X x y)
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [ha,hb,choiOp,Matrix.vecMulVec,choiKet,Matrix.one_apply]

omit [Fintype B] [DecidableEq B] in
theorem Complete.positive {F : Operation A B} (h : Complete F) : (choi F).PosSemidef := by
  rw [← beside_bell]
  exact h _ _ (Matrix.posSemidef_vecMulVec_self_star _)

omit [Fintype B] [DecidableEq B] [DecidableEq A] [DecidableEq ι] in
theorem applyK_complete (P : ι → Matrix B A ℂ) : Complete (applyK P) := by
  intro R _ _ X hx
  rw [beside_kraus,applyK_eval]
  exact Matrix.posSemidef_sum _ (fun i _ => hx.mul_mul_conjTranspose_same _)

theorem complete_iff (F : Operation A B) :
    Complete F ↔ (choi F).PosSemidef := by
  refine ⟨Complete.positive,fun hf => ?_⟩
  obtain ⟨P,rfl⟩ := kraus hf
  exact applyK_complete P

#print axioms beside_kraus
#print axioms beside_bell
#print axioms complete_iff
end Phase.Radius.Slot
