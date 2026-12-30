import StopBridgeFeedProfile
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
open Phase.Certification.Integrated.Cuts.Sequential
open Phase.Certification.Integrated.Cuts.Sequential.Instruments
variable {A : ι → Register} {B : Register}
theorem Run.rawInside (N : Readout B A)
    {Z : E → Mat B.X} {G : N.Event → Ω → E → ℝ}
    (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) N.events.mass)
    (hn : ∀ i, N.events.good i → Run σ Ω S X
      (.active s₀ k₀ (fun x => N.transfer (Z x) i)) (G i)) :
    Run σ Ω S X (.active s₀ k₀ Z) (Aggregate N.events.mass G) := by
  let _ : ∀ i : N.events.X, Fintype (N.output i).X := fun i => (N.output i).finite
  let _ : ∀ i : N.events.X, DecidableEq (N.output i).X := fun i => (N.output i).decide
  refine .inside (A:=fun i : N.events.X => (N.output i).X) (normalized N.valid)
    N.events.full hm fun i hi => ?_
  have he : (MeasurablePolicy.instrument N.operation i).push ∘ Z =
      fun x => N.transfer (Z x) i := funext fun x => N.transfer_eq (Z x) i
  rw [he]
  exact hn i hi

theorem Run.rawOutside (N : Readout B A)
    {Z : E → Mat B.X} {G : N.Event → Ω → E → ℝ}
    (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) N.events.mass)
    (hn : ∀ i, N.events.good i → Run σ Ω S (fun x => N.transfer (Z x) i) .free (G i)) :
    Run σ Ω S Z .free (Aggregate N.events.mass G) := by
  let _ : ∀ i : N.events.X, Fintype (N.output i).X := fun i => (N.output i).finite
  let _ : ∀ i : N.events.X, DecidableEq (N.output i).X := fun i => (N.output i).decide
  refine .outside (A:=fun i : N.events.X => (N.output i).X) (normalized N.valid)
    N.events.full hm fun i hi => ?_
  have he : (MeasurablePolicy.instrument N.operation i).push ∘ Z =
      fun x => N.transfer (Z x) i := funext fun x => N.transfer_eq (Z x) i
  rw [he]
  exact hn i hi

#print axioms Run.rawInside
#print axioms Run.rawOutside
end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
