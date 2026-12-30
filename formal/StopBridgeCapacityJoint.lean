import StopBridgeCapacityPreparation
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
theorem Plan.witness (h : Plan f Ω ks X P) : Witness f (ks.length+1) X P := by
  induction h with
  | last hc => exact witness_last hc _ _
  | step hc _ ih => exact witness_step hc ih

theorem Physical.tester (hu : ∀ θ, (f θ)ᴴ * f θ = 1) (h : Physical f ks P) :
    ∃ J : Ω → Mat (Slots (ks.length+1) D), JointTester J ∧
      ∀ y θ, P y θ = rp (J y) (copies (ks.length+1) (choiOp (f θ))) := by
  obtain ⟨A,hA,dA,ρ,hρ,ht,hp⟩ := (physical_iff hu).mp h
  obtain ⟨H,hh,hn,he⟩ := hp.witness
  obtain ⟨J,hj,hg⟩ := specialize hρ H hh
  refine ⟨J,⟨hj,?_⟩,?_⟩
  · intro K hK
    simp only [Matrix.sum_mul,Matrix.trace_sum,hg,hn K hK,ht]
  intro y θ
  rw [he,rp,rp,hg]

theorem Physical.joint {f : Params p → Mat D} {A : Option (Fin p) → Mat D}
    {P : Ω → Params p → ℝ} (hu : Sensor f A) (h : Physical f ks P) :
    ∃ J : Ω → Mat (Slots (ks.length+1) D), JointTester J ∧
      outputLaw J f = fun θ y => P y θ := by
  obtain ⟨J,hj,he⟩ := h.tester hu.unitary
  exact ⟨J,hj,funext fun θ => funext fun y => (he y θ).symm⟩

#print axioms Plan.witness
#print axioms Physical.tester
#print axioms Physical.joint
end Phase.MemorySchedule.Capacity
