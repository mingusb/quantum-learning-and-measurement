import StopBridgeOrderedIndices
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
def prefixRows {ι : Type} (n : Option ι → Type) (s : Finset ι) (A : Type) :
    (Row (fun i => n (some i)) s × (n none × A)) ≃
      (Row n (insertNone s) × A) :=
  let e := prefixIndices s
  let m := fun j : ↥(insertNone s) => n j
  (enter (fun i => m (e i)) A).trans (onIndices m e A)

omit [Fintype α] [DecidableEq α] in
theorem prefix_apply (s : Finset ι) {n : Option ι → Type} (K : ∀ j, Mat (n j))
    (Z : Mat α) :
    ((Stream.tensor (onWord (insertNone s) K)) ⊗ₖ Z).submatrix
      (prefixRows n s α) (prefixRows n s α) =
        Stream.tensor (onWord s (fun i => K (some i))) ⊗ₖ (K none ⊗ₖ Z) := by
  let e := prefixIndices s
  let m := fun i => n (e i)
  let f := enter m α
  have h := indices_apply e (onWord (insertNone s) K) Z
  exact (congrArg (fun H => Matrix.submatrix H f f) h).trans
    (enter_apply (n:=m) (fun i => K (e i)) Z)

def mapRows {ι J : Type} (n : J → Type) (s : Finset ι) (e : ι ↪ J) (A : Type) :
    (Row (fun i => n (e i)) s × A) ≃ (Row n (s.map e) × A) :=
  onIndices (fun j : ↥(s.map e) => n j) (s.equivMap e) A

omit [Fintype α] [DecidableEq α] in
theorem map_apply (s : Finset ι) (e : ι ↪ J) {n : J → Type} (K : ∀ j, Mat (n j))
    (Z : Mat α) :
    (Stream.tensor (onWord (s.map e) K) ⊗ₖ Z).submatrix
      (mapRows n s e α) (mapRows n s e α) =
        Stream.tensor (onWord s (fun i => K (e i))) ⊗ₖ Z :=
  indices_apply (s.equivMap e) (onWord (s.map e) K) Z

#print axioms prefix_apply
#print axioms map_apply
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
