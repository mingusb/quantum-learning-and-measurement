import StopBridgeCapacityCompose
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
variable {F : ι → Type} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  {N : ∀ i, Operation A (F i)} {J : ι → Type} [∀ i, Fintype (J i)]
omit [DecidableEq A] in
theorem normalized_iff : Normalized C ↔
    ∀ K : Mat (D × D), Channel K → ∀ X : Mat A,
      ∑ i, ((C i).push (K ⊗ₖ X)).trace = X.trace := by
  simp only [Normalized,Admissible,effect,Matrix.sum_mul,Matrix.trace_sum,Operation.trace_push]

theorem complete_trace (hn : Complete N) (X : Mat A) :
    ∑ i, ((N i).push X).trace = X.trace := by
  simp only [Operation.trace_push,← Matrix.trace_sum,← Matrix.sum_mul,
    show ∑ i, (N i).pull 1 = 1 from hn,Matrix.one_mul]

theorem normalized_pre {T : ∀ i, J i → Operation (Entry D (F i)) B}
    (hn : Complete N) (ht : ∀ i, Normalized (T i)) :
    Normalized (fun z : Σ i, J i => pre (N z.1) (T z.1 z.2)) := by
  apply normalized_iff.mpr
  intro K hk X
  rw [Fintype.sum_sigma]
  simp only [pre_apply]
  exact (sum_congr rfl fun i _ => normalized_iff.mp (ht i) K hk _).trans
    (complete_trace hn X)

theorem normalized_merge {T : ∀ i, Ω → Operation (Entry D (F i)) B}
    (hn : Complete N) (ht : ∀ i, Normalized (T i)) :
    Normalized (fun y => merge (fun i => pre (N i) (T i y))) := by
  apply normalized_iff.mpr
  intro K hk X
  simp only [merge_apply,Matrix.trace_sum,pre_apply]
  rw [sum_comm]
  exact (sum_congr rfl fun i _ => normalized_iff.mp (ht i) K hk _).trans
    (complete_trace hn X)

omit [DecidableEq A] [DecidableEq B] [DecidableEq R] [Fintype R] in
theorem evaluated_pre (N : Operation A B) (T : Operation (Entry D B) R) :
    evaluated f X (pre N T) = evaluated f (N.push ∘ X) T := by
  funext θ
  exact pre_apply _ _ _ _

#print axioms normalized_iff
#print axioms normalized_pre
#print axioms normalized_merge
#print axioms evaluated_pre
end Phase.MemorySchedule.Capacity
