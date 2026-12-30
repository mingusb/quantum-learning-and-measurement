import StopBridgeOrderedBranch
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
namespace Packet
def emptyGate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Empty → Gate E :=
  Empty.elim

def emptyWire (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Type) :
    (Row (Sites (emptyGate E)) ∅ × A) ≃ A where
  toFun := Prod.snd
  invFun z := (fun i => i.val.elim,z)
  left_inv z := by
    refine Prod.ext ?_ rfl
    funext i
    exact i.val.elim
  right_inv _ := rfl

def finish (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Operation α β) :
    Packet E α β where
  labels := Empty
  records := Unit
  labelsFinite := inferInstance
  labelsDec := inferInstance
  recordsFinite := inferInstance
  slots _ := ∅
  time := Empty.elim
  gate := emptyGate E
  transform _ := C.reindex (emptyWire E α)

variable (C : Operation α β)
omit [FiniteDimensional ℝ E] [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem finish_run (K : (finish E C).Inputs) (Z : Mat α) :
    (finish E C).run K Z = C.push Z := by
  rw [run]
  change (∑ _ : Unit, (C.reindex (emptyWire E α)).push
    (Stream.tensor (onWord (∅ : Finset Empty) K) ⊗ₖ Z)) = _
  erw [Fintype.sum_unique,Operation.reindex_action]
  apply congrArg C.push
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  erw [Stream.tensor_apply,Fintype.prod_empty,one_mul]
  rfl

omit [DecidableEq β] [DecidableEq α] in
theorem finish_valid (h : ∀ Z : Mat α, (C.push Z).trace = Z.trace) :
    (finish E C).Valid s₀ k₀ := by
  refine ⟨⟨fun j => Empty.elim j,fun _ j => Empty.elim j⟩,
    fun j => Empty.elim j,fun j => Empty.elim j,?_⟩
  intro K _ Z
  rw [finish_run,h]

#print axioms finish_run
#print axioms finish_valid
end Packet
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
