import StopBridgeOrderedSeed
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
variable (P : Packet E α β)

def initialized (V : Mat α) (w : P.records) : Operation (P.entry w) β :=
  (P.transform w).after (seed (P.entry w) V)

omit [FiniteDimensional ℝ E] [DecidableEq β] [Fintype β] [DecidableEq α] in
theorem realize_run (V : Mat α) (K : P.Inputs) :
    Exclusive.output P.slots (P.initialized V) K = P.run K (V * Vᴴ) := by
  refine sum_congr rfl fun w _ => ?_
  rw [Exclusive.branch,initialized,Operation.after_action,seed_push]

theorem Valid.realize {P : Packet E α β} (hp : P.Valid (σ i) k₀)
    (hZ : Z.PosSemidef) (ht : Z.trace = 1) :
    Flexible σ i β (fun x => P.act x Z) := by
  obtain ⟨V,hv⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hZ.nonneg
  rw [star_eq_conjTranspose] at hv
  have he : (fun x => P.act x Z) =
      Exclusive.output P.slots (P.initialized V) ∘ installed P.gate := by
    funext x
    rw [Function.comp_apply,realize_run,← hv]
    rfl
  rw [he]
  refine Flexible.recorded hp.times hp.chosen ?_
  intro K hk
  rw [← Matrix.trace_sum]
  change (Exclusive.output P.slots (P.initialized V) K).trace = _
  rw [realize_run,← hv,hp.normal K hk,ht]

#print axioms realize_run
#print axioms Valid.realize
end Packet
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
