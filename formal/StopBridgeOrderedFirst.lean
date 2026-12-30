import StopBridgeOrderedPrepend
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
variable (P : Packet E γ β) (C : Operation (Port a × α) γ)
omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem first_valid {t : ℕ} (ht : t < s₀.length) (hm : a ∈ (s₀.menu t).choices)
    (hc : Preserves a C) (hp : P.Valid s₀ (t+1)) :
    (P.first C t).Valid s₀ t := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rintro (_|j)
    · exact ht
    · exact hp.times.before j
  · rintro w (_|j) hj (_|k) hk h
    · rfl
    · exact False.elim ((Nat.ne_of_lt (hp.later k)) h)
    · exact False.elim ((Nat.ne_of_lt (hp.later j)) h.symm)
    exact congrArg some (hp.times.unique w j (some_mem_insertNone.mp hj)
      k (some_mem_insertNone.mp hk) h)
  · rintro (_|j)
    · exact le_rfl
    exact le_trans (Nat.le_succ t) (hp.later j)
  · rintro (_|j)
    · exact hm
    exact hp.chosen j
  intro K hk Z
  rw [P.first_run]
  exact (hp.normal _ (fun j => hk (some j)) _).trans (hc _ (hk none) Z)

#print axioms first_valid
end Packet
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
