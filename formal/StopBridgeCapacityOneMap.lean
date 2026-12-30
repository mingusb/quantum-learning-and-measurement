import StopBridgeCapacityLoop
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
def unlabelled (L : ι → Matrix B A ℂ) : Operation A B := ⟨ι,inferInstance,L⟩

omit [Fintype A] [DecidableEq A] in
theorem unlabelled_effect (L : ι → Matrix B A ℂ) :
    (unlabelled L).pull 1 = ∑ i, (one (L i)).pull 1 := by
  change (∑ i, (L i)ᴴ * 1 * L i) = _
  refine sum_congr rfl fun i _ => ?_
  change _ = ∑ _ : Unit, (L i)ᴴ * 1 * L i
  rw [Fintype.sum_unique]

omit [DecidableEq A] in
theorem unlabelled_normal {L : ι → Matrix B (Entry D A) ℂ}
    (hl : Normalized (fun i => one (L i))) :
    Normalized (fun _ : Unit => unlabelled L) := by
  intro K hk Z
  rw [effect,Fintype.sum_unique,unlabelled_effect]
  exact hl K hk Z

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] in
theorem source_sum (U : Mat D) (X : ι → Mat A) :
    source U (∑ i, X i) = ∑ i, source U (X i) := by
  ext i j
  simp only [source,kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] [Fintype B] in
theorem evaluated_decompose (C : Operation (Entry D A) B) (U : Mat D)
    (X : ι → Mat A) :
    C.push (source U (∑ i, X i)) = ∑ i, C.push (source U (X i)) := by
  rw [source_sum]
  exact map_sum C.map (fun i => source U (X i)) _

#print axioms unlabelled_normal
#print axioms evaluated_decompose
end Phase.MemorySchedule.Capacity
