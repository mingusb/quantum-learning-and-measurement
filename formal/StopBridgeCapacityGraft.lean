import StopBridgeCapacityInsert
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
variable {m : ℕ} {f : Θ → Mat D} {X : Θ → Mat A} {P : Ω → Θ → ℝ}
  {C : ι → Operation (Entry D A) B}
def graft (C : Operation (Entry D A) B) (H : Mat (Slots m D × B)) :
    Mat (Slots (m+1) D × A) :=
  ((accompany (Slots m D) C).pull H).submatrix insert.symm insert.symm

omit [DecidableEq A] [Fintype A] [DecidableEq B] in
theorem graft_pos (C : Operation (Entry D A) B) {H : Mat (Slots m D × B)}
    (h : H.PosSemidef) : (graft C H).PosSemidef :=
  ((accompany _ C).pull_psd h).submatrix _

omit [DecidableEq A] [DecidableEq B] in
theorem graft_pair (C : Operation (Entry D A) B) (H : Mat (Slots m D × B))
    (K : Fin (m+1) → Mat (D × D)) (Z : Mat A) :
    (graft C H * (tensor K ⊗ₖ Z)).trace =
    (H * (tensor (Fin.tail K) ⊗ₖ C.push (K 0 ⊗ₖ Z))).trace := by
  rw [graft,submatrix_pair,inserted,Operation.pairing,accompany_apply]

omit [DecidableEq A] [DecidableEq B] in
theorem graft_read (C : Operation (Entry D A) B) (H : Mat (Slots m D × B))
    (U : Mat D) (Z : Mat A) :
    rp (graft C H) (copies (m+1) (choiOp U) ⊗ₖ Z) =
    rp H (copies m (choiOp U) ⊗ₖ C.push (source U Z)) := by
  rw [rp,copies,graft_pair]
  rfl

#print axioms graft_pos
#print axioms graft_pair
#print axioms graft_read
end Phase.MemorySchedule.Capacity
