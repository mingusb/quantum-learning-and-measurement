import StopBridgeCapacityComplete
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
theorem Plan.process {Q : ι → Ω → Θ → ℝ} (hn : Complete N)
    (h : ∀ i, Plan f Ω ks ((N i).push ∘ X) (Q i)) :
    Plan f Ω ks X (marginal Q) := by
  cases ks with
  | nil =>
    choose T ht he using fun i => (h i).terminal
    convert Plan.last (X:=X) (normalized_merge hn ht) using 1
    funext y θ
    simp only [marginal,he,finalLaw,evaluated,source,merge_apply,pre_apply,Function.comp_apply,
      Matrix.trace_sum,Complex.re_sum]
  | cons k ks =>
    choose J hJ T R ht hr he using fun i => (h i).peel
    rw [congrArg marginal (funext he),flatten R]
    exact .step (normalized_pre hn ht) (fun z => by rw [evaluated_pre]; exact hr _ _)

theorem Plan.preset (N : Operation A B) (hn : N.pull 1 = 1)
    (h : Plan f Ω ks (N.push ∘ X) P) : Plan f Ω ks X P := by
  have hc : Complete (fun _ : Unit => N) := by simpa [Complete] using hn
  simpa only [show marginal (fun _ : Unit => P) = P by
    funext y θ; simp [marginal]] using Plan.process hc (fun _ => h)

theorem closed (f : Θ → Mat D) (ks : List ℕ) :
    MeasurablePolicy.Closed (@Plan D Θ _ _ f Ω _ ks) :=
  fun hn h => Plan.process hn h

theorem scalable (f : Θ → Mat D) (ks : List ℕ) :
    MeasurablePolicy.Scalable (@Plan D Θ _ _ f Ω _ ks) :=
  fun h r _ => h.scale r

#print axioms Plan.process
#print axioms Plan.preset
#print axioms closed
#print axioms scalable
end Phase.MemorySchedule.Capacity
