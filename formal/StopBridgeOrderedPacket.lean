import StopBridgeOrderedPort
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
structure Packet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (α β : Type) where
  labels : Type
  records : Type
  labelsFinite : Fintype labels
  labelsDec : DecidableEq labels
  recordsFinite : Fintype records
  slots : records → Finset labels
  time : labels → ℕ
  gate : labels → Gate E
  transform : ∀ w, Operation (Row (Sites gate) (slots w) × α) β

attribute [instance] Packet.labelsFinite Packet.labelsDec Packet.recordsFinite

namespace Packet
variable (P : Packet E α β)

abbrev entry (w : P.records) := Row (Sites P.gate) (P.slots w)

abbrev Inputs := ∀ j, Mat (Sites P.gate j)

def run (K : P.Inputs) (Z : Mat α) : Mat β :=
  ∑ w, (P.transform w).push (Stream.tensor (onWord (P.slots w) K) ⊗ₖ Z)

def act (x : E) (Z : Mat α) := P.run (installed P.gate x) Z

structure Valid (s : Segment E) (r : ℕ) : Prop where
  times : ClassicalTimes P.slots P.time s.length
  later : ∀ j, r ≤ P.time j
  chosen : ∀ j, P.gate j ∈ (s.menu (P.time j)).choices
  normal : ∀ K : P.Inputs, (∀ j, proc (P.gate j).slice (K j)) →
    ∀ Z : Mat α, (P.run K Z).trace = Z.trace

omit [FiniteDimensional ℝ E] [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem run_scale (K : P.Inputs) (Z : Mat α) (w : ℝ) :
    P.run K (w • Z) = w • P.run K Z := by
  rw [run,run,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [kronecker_smul]
  exact map_smul (P.transform j).map w _

end Packet

abbrev Port (a : Gate E) := a.space × a.space

def Preserves (a : Gate E) (C : Operation (Port a × α) γ) :=
  ∀ K, proc a.slice K → ∀ Z : Mat α, (C.push (K ⊗ₖ Z)).trace = Z.trace

#print axioms Packet.run_scale
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
