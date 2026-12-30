import StopBridgeOrderedFirst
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
variable [Fintype ι] [DecidableEq ι]
  {A : ι → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  (D : ∀ j, Packet E (A j) β) (C : ∀ j, Operation α (A j))
def options (j : Σ i, (D i).labels) := (D j.1).gate j.2

def split : Packet E α β where
  labels := Σ i, (D i).labels
  records := Σ i, (D i).records
  labelsFinite := inferInstance
  labelsDec := inferInstance
  recordsFinite := inferInstance
  slots w := ((D w.1).slots w.2).map (Function.Embedding.sigmaMk (β := fun r => (D r).labels) w.1)
  time j := (D j.1).time j.2
  gate := options D
  transform w :=
    (((D w.1).transform w.2).after (accompany ((D w.1).entry w.2) (C w.1))).reindex
      (mapRows (Sites (options D)) ((D w.1).slots w.2) (Function.Embedding.sigmaMk (β := fun r => (D r).labels) w.1) α).symm

omit [FiniteDimensional ℝ E] [Fintype β] [DecidableEq α] [DecidableEq β]
  [∀ j, DecidableEq (A j)] in
theorem split_run (K : (split D C).Inputs) (Z : Mat α) :
    (split D C).run K Z =
      ∑ i, (D i).run (fun j => K ⟨i,j⟩) ((C i).push Z) := by
  rw [run]
  erw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change ((((D i).transform j).after (accompany ((D i).entry j) (C i))).reindex
    (mapRows (Sites (options D)) ((D i).slots j) (Function.Embedding.sigmaMk (β := fun r => (D r).labels) i) α).symm).push
    (Stream.tensor (onWord (((D i).slots j).map (Function.Embedding.sigmaMk (β := fun r => (D r).labels) i)) K) ⊗ₖ Z) = _
  erw [Operation.reindex_action,Equiv.symm_symm,map_apply,Operation.after_action,
    accompany_apply]
  rfl

omit [FiniteDimensional ℝ E] [Fintype β] [DecidableEq α] [DecidableEq β]
  [∀ j, DecidableEq (A j)] in
theorem split_act (x : E) (Z : Mat α) :
    (split D C).act x Z = ∑ i, (D i).act x ((C i).push Z) := split_run D C _ Z

#print axioms split_run
#print axioms split_act
end Packet
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
