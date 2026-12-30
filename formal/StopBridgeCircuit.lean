import StopBridgeInstrument

/-!
# Composing finite Kraus descriptions

A live qubit on a prefix is a completely positive function of that
prefix. These operations append a fresh factor, change coordinates,
or apply a fixed map, always exhibiting the new Kraus operators.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Operation

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def single (K : Matrix β α ℂ) : Operation α β :=
  ⟨Unit,inferInstance,fun _ => K⟩

omit [Fintype β] in
theorem single_action (K : Matrix β α ℂ) (X : Mat α) :
    (single K).push X = K * X * Kᴴ := by
  change (∑ _ : Unit, K * X * Kᴴ) = _
  rw [Fintype.sum_unique]

def zero (α β : Type) : Operation α β := single 0

omit [Fintype β] in
theorem zero_action (X : Mat α) : (zero α β).push X = 0 := by simp [zero,single_action]

def after (P : Operation β γ) (Q : Operation α β) : Operation α γ where
  aux := P.aux × Q.aux
  finite := inferInstance
  op z := P.op z.1 * Q.op z.2

omit [Fintype γ] in
theorem after_action (P : Operation β γ) (Q : Operation α β) (X : Mat α) :
    (P.after Q).push X = P.push (Q.push X) := by
  change (∑ z : P.aux × Q.aux, P.op z.1 * Q.op z.2 * X * (P.op z.1 * Q.op z.2)ᴴ) = _
  simp only [push,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    conjTranspose_mul,Matrix.mul_assoc]

def beside (Q : Operation α β) (γ : Type) [DecidableEq γ] : Operation (α × γ) (β × γ) where
  aux := Q.aux
  finite := inferInstance
  op j := Q.op j ⊗ₖ (1 : Mat γ)

omit [Fintype β] in
theorem beside_action [DecidableEq γ] (Q : Operation α β) (X : Mat α) (Y : Mat γ) :
    (Q.beside γ).push (X ⊗ₖ Y) = Q.push X ⊗ₖ Y := by
  simp only [beside,push,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
  rfl

def reindex (Q : Operation α β) (e : γ ≃ α) : Operation γ β where
  aux := Q.aux
  finite := inferInstance
  op j := (Q.op j).submatrix id e

omit [Fintype β] in
theorem reindex_action (Q : Operation α β) (e : γ ≃ α) (X : Mat γ) :
    (Q.reindex e).push X = Q.push (X.submatrix e.symm e.symm) := by
  refine sum_congr rfl fun j _ => ?_
  ext i k
  simp only [reindex,Matrix.mul_apply,conjTranspose_apply,submatrix_apply,id_eq]
  rw [← e.symm.sum_comp (fun z => (∑ r, Q.op j i (e r) * X r z) * star (Q.op j k (e z)))]
  refine sum_congr rfl fun z _ => ?_
  rw [← e.symm.sum_comp (fun r => Q.op j i (e r) * X r (e.symm z))]
  simp only [Equiv.apply_symm_apply]

#print axioms single_action
#print axioms after_action
#print axioms beside_action
#print axioms reindex_action

end Operation
end QuantumLearning.StopBridge
