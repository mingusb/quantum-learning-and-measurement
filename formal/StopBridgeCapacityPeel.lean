import StopBridgeCapacityResponse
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
theorem Plan.terminal (h : Plan f Ω [] X P) :
    ∃ C : Ω → Operation (Entry D A) Unit, Normalized C ∧ P = finalLaw f X C := by
  cases h with
  | last hc => exact ⟨_,hc,rfl⟩

theorem Plan.peel (h : Plan f Ω (k::ks) X P) :
    ∃ (I : Type) (_ : Fintype I) (C : I → Operation (Entry D A) (Direction k))
      (Q : I → Ω → Θ → ℝ), Normalized C ∧
      (∀ i, Plan f Ω ks (evaluated f X (C i)) (Q i)) ∧ P = marginal Q := by
  cases h with
  | step hc hn => exact ⟨_,_,_,_,hc,hn,rfl⟩

omit [Fintype Ω] in
theorem flatten {I : ι → Type} [∀ i, Fintype (I i)] (Q : ∀ i, I i → Ω → Θ → ℝ) :
    marginal (fun i => marginal (Q i)) =
      marginal (fun j : Σ i, I i => Q j.1 j.2) := by
  funext y θ
  exact (Fintype.sum_sigma (fun j : Σ i, I i => Q j.1 j.2 y θ)).symm

omit [DecidableEq A] in
theorem Plan.refinement {x : Θ → Ket A} (T : Operation (Entry D A) B)
    (h : Plan f Ω ks (evaluated f (state ∘ x) T) P) :
    ∃ Q : T.aux → Ω → Θ → ℝ, (∀ i, Plan f Ω ks (state ∘ amplitude f x T i) (Q i)) ∧
      P = marginal Q :=
  h.split (branch f x T) (refine_state f x T)

#print axioms Plan.terminal
#print axioms Plan.peel
#print axioms flatten
#print axioms Plan.refinement
end Phase.MemorySchedule.Capacity
