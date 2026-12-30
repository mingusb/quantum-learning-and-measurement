import StopBridgeFeedPlan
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
variable [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ] {good : ι → Prop}
  {A : ι → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  {C : ∀ j, Operation α (A j)} {Q : ι → Ω → J → ℝ}

theorem outside (hu : ∀ j, (U j).PosSemidef)
    (hc : MeasurablePolicy.Normalized μ C) (hg : ∀ᵐ j ∂μ, good j)
    (hm : ∀ y j, AEStronglyMeasurable (fun i => Q i y j) μ)
    (h : ∀ i, good i → Protocol (sampled (Flexible σ) ρ) Ω S ((C i).push ∘ U) (Q i)) :
    Protocol (sampled (Flexible σ) ρ) Ω S U (Aggregate μ Q) := by
  have hs := sampled_model (honest (flexible_bound σ)) ρ
  exact select (R:=@Declared.Protocol J I (sampled (Flexible σ) ρ) Ω _ S)
    (fun h k => .process h k) (fun h w _ => Schedules.scale h w)
    hc hg hm (show (⊤ : Submodule ℝ (J → ℝ)).FG from Module.Finite.fg_top)
    (fun _ _ _ => Submodule.mem_top)
    (fun i hi => Schedules.distribution (h i hi) hs (fun j => (C i).push_psd (hu j))) h

omit [Fintype J] in
theorem positive (hy : controls σ i β Y) (x : E) : (Y x).PosSemidef :=
  ((honest (flexible_bound σ)).closure i (covered σ i hy)).1 x

theorem supply {M : Report β} {G : M.events.X → Ω → E → ℝ}
    (hs : S.Finite) (hu : ∀ j, (U j).PosSemidef) (hy : ∀ x, (Y x).PosSemidef)
    (ha : Schedules.Allowed (controls σ) i Y M) (hg : M.Measurable G)
    (h : ∀ k, M.events.good k → Protocol (sampled (Flexible σ) ρ) Ω (Declared.after S i)
      (fun j => U j ⊗ₖ M.output Y k (ρ j)) (fun y => G k y ∘ ρ)) :
    Protocol (sampled (Flexible σ) ρ) Ω S U (fun y => M.expected G y ∘ ρ) := by
  refine Schedules.supply (M:=M) (Y:=Y ∘ ρ) (G:=fun k y => G k y ∘ ρ) (i:=i)
    (sampled_model (honest (flexible_bound σ)) ρ) hs hu (fun j => hy (ρ j))
    (fun B he => covered σ i (ha B he) J ρ) (fun y j => hg y (ρ j)) h

#print axioms outside
#print axioms positive
#print axioms supply
end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
