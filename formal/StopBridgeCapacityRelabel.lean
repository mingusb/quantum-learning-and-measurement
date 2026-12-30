import StopBridgeCapacityRecord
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
variable {H : Type} [Fintype H] {m r h : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {M : Matrix (Fin h) (Direction p) ℝ}
variable {J : Ω → Mat (Slots m D)} {A : Option (Fin r) → Mat D}
  {P : Ω → Params r → ℝ}
theorem relabel_tester (ht : JointTester J) (e : ι ≃ Ω) :
    JointTester (J ∘ e) := by
  refine ⟨fun i => ht.1 _,?_⟩
  intro C hc
  rw [show (∑ i, (J ∘ e) i) = ∑ y, J y from e.sum_comp J]
  exact ht.2 C hc

theorem relabel_register (h : FixedRegister f m p P) (e : ι ≃ Ω) :
    FixedRegister f m p (P ∘ e) := by
  obtain ⟨ρ,C,N,hρ,ht,hc,hn,he⟩ := h
  refine ⟨ρ,C,N ∘ e,hρ,ht,hc,⟨fun i => hn.positive _,?_⟩,fun i => he _⟩
  exact (e.sum_comp N).trans hn.total

theorem relabel_info (P : Ω → Params r → ℝ) (e : Fin h ≃ Ω) :
    recordFisher (fun i => P (e i) 0) (gradients (fun θ i => P (e i) θ)) =
      infoMatrix P := by
  ext i j
  exact e.sum_comp (fun y => partialAtZero (P y) i * partialAtZero (P y) j / P y 0)

#print axioms relabel_tester
#print axioms relabel_register
#print axioms relabel_info
end Phase.MemorySchedule.Capacity
