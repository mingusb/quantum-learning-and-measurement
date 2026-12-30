import StopBridgeCapacityObserved
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
def merge (C : ι → Operation A B) : Operation A B where
  aux := Σ i, (C i).aux
  finite := inferInstance
  op z := (C z.1).op z.2

def compose (C : Operation A B) (T : Operation B R) : Operation A R where
  aux := T.aux × C.aux
  finite := inferInstance
  op z := T.op z.1 * C.op z.2

def beside (D : Type) [DecidableEq D] (C : Operation A B) :
    Operation (D × A) (D × B) where
  aux := C.aux
  finite := inferInstance
  op i := (1 : Mat D) ⊗ₖ C.op i

def pre (C : Operation A B) (T : Operation (Entry D B) R) : Operation (Entry D A) R :=
  compose (beside _ C) T

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem merge_apply (C : ι → Operation A B) (X : Mat A) :
    (merge C).push X = ∑ i, (C i).push X :=
  Fintype.sum_sigma _

omit [DecidableEq A] [DecidableEq B] [DecidableEq R] [Fintype R] in
theorem compose_apply (C : Operation A B) (T : Operation B R) (X : Mat A) :
    (compose C T).push X = T.push (C.push X) := by
  change ∑ z : T.aux × C.aux, T.op z.1 * C.op z.2 * X * (T.op z.1 * C.op z.2)ᴴ = _
  simp only [Operation.push,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem beside_apply (C : Operation A B) (K : Mat D) (X : Mat A) :
    (beside D C).push (K ⊗ₖ X) = K ⊗ₖ C.push X := by
  simp only [beside,Operation.push,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext i j
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]
  rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq R] [Fintype R] in
theorem pre_apply (C : Operation A B) (T : Operation (Entry D B) R) (K : Mat (D × D))
    (X : Mat A) :
    (pre C T).push (K ⊗ₖ X) = T.push (K ⊗ₖ C.push X) := by
  rw [pre,compose_apply,beside_apply]

#print axioms merge_apply
#print axioms compose_apply
#print axioms beside_apply
#print axioms pre_apply
end Phase.MemorySchedule.Capacity
