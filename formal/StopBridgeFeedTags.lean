import StopBridgeOrderedReadout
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
variable [Fintype ι] [DecidableEq ι]
  {A : ι → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
def tag (j : ι) (P : Packet E α (A j)) : Packet E α (Σ i, A i) where
  labels := P.labels
  records := P.records
  labelsFinite := inferInstance
  labelsDec := inferInstance
  recordsFinite := inferInstance
  slots := P.slots
  time := P.time
  gate := P.gate
  transform w := (Operation.single (view A j)ᴴ).after (P.transform w)

omit [FiniteDimensional ℝ E] [DecidableEq α] [Fintype ι] in
theorem tag_run (j : ι) (P : Packet E α (A j)) (K : P.Inputs) (Z : Mat α) :
    (tag j P).run K Z = (view A j)ᴴ * P.run K Z * view A j := by
  unfold Packet.run
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun w _ => ?_
  change ((Operation.single (view A j)ᴴ).after (P.transform w)).push _ = _
  erw [Operation.after_action,Operation.single_action,Matrix.conjTranspose_conjTranspose]
  rfl

omit [DecidableEq α] in
theorem tag_valid (j : ι) {P : Packet E α (A j)} (h : P.Valid s₀ k₀) :
    (tag j P).Valid s₀ k₀ := by
  refine ⟨h.times,h.later,h.chosen,?_⟩
  intro K hk Z
  erw [tag_run,Matrix.trace_mul_cycle, on,Matrix.one_mul,h.normal K hk]

omit [FiniteDimensional ℝ E] [DecidableEq α] [Fintype ι] in
theorem tag_act (j : ι) (P : Packet E α (A j)) (x : E) (Z : Mat α) :
    (tag j P).act x Z = (view A j)ᴴ * P.act x Z * view A j := tag_run _ _ _ _

#print axioms tag_run
#print axioms tag_valid
#print axioms tag_act
end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
