import StopBridgeFeedInside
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
omit [DecidableEq β] in
theorem Inside.distribution (h : Inside σ ρ S s₀ k₀ U V L)
    (hu : ∀ j, (U j).PosSemidef) (hv : ∀ j, (V j).PosSemidef) :
    Distribution (fun j => U j ⊗ₖ V j) L := by
  obtain ⟨γ,_,_,D,hd,hp⟩ := h
  have hm := sampled_model (honest (flexible_bound σ)) ρ
  have hh := Schedules.distribution hp hm (fun j => (hu j).kronecker (D.act_pos _ (hv j)))
  refine ⟨hh.pos,fun j => (hh.total j).trans ?_⟩
  have he : (D.act (ρ j) (V j)).trace = (V j).trace :=
    hd.normal _ (fun k => StopHull.Unitary.physical ((D.gate k).unitary (ρ j))) _
  rw [trace_kronecker,trace_kronecker,he]

omit [Fintype J] [DecidableEq γ] [DecidableEq β] in
theorem Inside.step {r t : ℕ} {C : Operation (Port a × β) γ}
    (hr : r ≤ t) (ht : t < s₀.length) (hm : a ∈ (s₀.menu t).choices) (hc : Preserves a C)
    (h : Inside σ ρ S s₀ (t+1) U (fun j => C.push (Choi a (ρ j) ⊗ₖ V j)) L) :
    Inside σ ρ S s₀ r U V L := by
  obtain ⟨δ,_,_,D,hd,hp⟩ := h
  have hh := D.first_valid C ht hm hc hd
  refine ⟨δ,inferInstance,inferInstance,D.first C t,{hh with later := fun j => hr.trans (hh.later j)},?_⟩
  simp only [Packet.first_act]
  exact hp

#print axioms Inside.distribution
#print axioms Inside.step
end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
