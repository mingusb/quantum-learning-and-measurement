import StopBridgeFeedReadout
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
variable {R : Type} [Fintype R] [DecidableEq R] {r₀ t₀ : ℕ}

theorem Run.circuit [Fintype ι] {V : Matrix (a.space × R) β ℂ}
    {T : ι → Matrix γ (a.space × R) ℂ}
    (hr : r₀ ≤ t₀) (ht : t₀ < s₀.length)
    (hm : a ∈ (s₀.menu t₀).choices)
    (hv : Vᴴ * V = 1) (hq : ∑ j, (T j)ᴴ * T j = 1)
    (h : Run σ Ω S X (.active s₀ (t₀+1) (fun x => (evolution a V T x).push (Y x))) P) :
    Run σ Ω S X (.active s₀ r₀ Y) P := by
  refine .call hr ht hm (connect_valid hv hq) ?_
  simp only [connect_run]
  exact h

theorem Run.unitary {Y : E → Mat (a.space × R)}
    (hr : r₀ ≤ t₀) (ht : t₀ < s₀.length)
    (hm : a ∈ (s₀.menu t₀).choices)
    (h : Run σ Ω S X (.active s₀ (t₀+1)
      (fun x => (a.U x ⊗ₖ (1 : Mat R)) * Y x * (a.U x ⊗ₖ (1 : Mat R))ᴴ)) P) :
    Run σ Ω S X (.active s₀ r₀ Y) P := by
  refine Run.circuit (V:=1) (T:=fun _ : Unit => (1 : Mat (a.space × R)))
    hr ht hm (by simp) (by simp) ?_
  simp only [ordinary]
  exact h

#print axioms Run.circuit
#print axioms Run.unitary
end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
