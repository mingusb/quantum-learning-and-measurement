import StopBridgeFeedRelease
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
namespace Menu
open WordFamily Exclusive
variable [FiniteDimensional ℝ E] {m : Menu E} {s₀ : Segment E} {σ : I → Segment E}
variable {i : I}
namespace Ordered
open Phase.MemorySchedule.Capacity
variable {γ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq β] {a : Gate E} {k₀ : ℕ}
namespace Feed
open QuantumLearning.StopBridge.MeasurablePolicy.Packet (view on off decode instrument)
variable [Fintype J] {U : J → Mat α} {V : J → Mat β} {L : Ω → J → ℝ}
def Inside (σ : I → Segment E) (ρ : J → E) (S : Set (List I)) (s : Segment E) (t : ℕ)
    (U : J → Mat α) (V : J → Mat β) (L : Ω → J → ℝ) : Prop :=
  ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (D : Packet E β γ),
    D.Valid s t ∧ Protocol (sampled (Flexible σ) ρ) Ω S
      (fun j => U j ⊗ₖ D.act (ρ j) (V j)) L

omit [Fintype J] in
theorem Inside.endBlock (h : Protocol (sampled (Flexible σ) ρ) Ω S
    (fun j => U j ⊗ₖ V j) L) : Inside σ ρ S s₀ k₀ U V L := by
  let C := Operation.single (1 : Mat β)
  have he (Z : Mat β) : C.push Z = Z := by simp [C,Operation.single_action]
  refine ⟨β,inferInstance,inferInstance,Packet.finish E C,Packet.finish_valid C (fun Z => by rw [he]),?_⟩
  simp only [Packet.act,Packet.finish_run,he]
  exact h

omit [Fintype J] in
theorem Inside.startBlock {Z : Mat β} (hz : Z.PosSemidef) (ht : Z.trace = 1)
    (h : Inside σ ρ (Declared.after S i) (σ i) 0 U (fun _ => Z) L) :
    Protocol (sampled (Flexible σ) ρ) Ω S U L := by
  obtain ⟨γ,_,_,D,hd,hp⟩ := h
  exact .step i ⟨_,hd.realize hz ht,rfl⟩ hp

#print axioms Inside.endBlock
#print axioms Inside.startBlock
end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
