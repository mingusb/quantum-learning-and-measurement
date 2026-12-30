import StopBridgeOrderedRealize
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
def Fits (s : Segment E) (t : ℕ) (X : E → Mat α) (Y : E → Mat β) : Prop :=
  ∀ {J : Type} [Fintype J] (ρ : J → E), ∃ P : Packet E α β,
    P.Valid s t ∧ ∀ j, P.act (ρ j) (X (ρ j)) = Y (ρ j)

omit [DecidableEq α] [DecidableEq β] [FiniteDimensional ℝ E] [Fintype β] in
theorem Packet.act_pos (P : Packet E α β) (x : E) (hZ : Z.PosSemidef) :
    (P.act x Z).PosSemidef := by
  refine posSemidef_sum _ fun w _ => (P.transform w).push_psd ?_
  exact (Stream.tensor_psd (fun j : ↥(P.slots w) =>
    (StopHull.Unitary.physical ((P.gate j).unitary x)).1)).kronecker hZ

omit [DecidableEq α] in
theorem Fits.bound (h : Fits s₀ k₀ X Y) (x : E) (hx : (X x).PosSemidef) :
    ‖Y x‖ ≤ (X x).trace.re := by
  obtain ⟨P,hp,he⟩ := h (fun _ : Unit => x)
  rw [← he ()]
  refine (QuantumLearning.Block.Learn.norm_le_trace (P.act_pos x hx).nonneg).trans_eq ?_
  exact congrArg Complex.re (hp.normal _
    (fun j => StopHull.Unitary.physical ((P.gate j).unitary x)) _)

theorem Fits.closed (h : Fits (σ i) k₀ (fun _ => Z) Y)
    (hZ : Z.PosSemidef) (ht : Z.trace = 1) : Closure (Flexible σ) i β Y := by
  intro J _ ρ
  obtain ⟨P,hp,he⟩ := h ρ
  exact ⟨_,hp.realize hZ ht,funext fun j => (he j).symm⟩

#print axioms Packet.act_pos
#print axioms Fits.bound
#print axioms Fits.closed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
