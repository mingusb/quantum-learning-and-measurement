import StopBridgeOrderedNormalize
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
open Phase.UnitaryMemory
open QuantumLearning.CombFactor (traceOut foldSub traceOut_smul traceOut_one)
variable {δ R : Type} [Fintype δ] [DecidableEq δ] [Fintype R] [DecidableEq R]
variable [Fintype ι] {V : Matrix (a.space × R) α ℂ} {T : ι → Matrix γ (a.space × R) ℂ}
  {r₀ t₀ : ℕ}

def connect (a : Gate E) (V : Matrix (a.space × R) α ℂ)
    (T : ι → Matrix γ (a.space × R) ℂ) : Operation (Port a × α) γ :=
  adapt a (unlabelled fun j => link V (T j))

omit [FiniteDimensional ℝ E] in
theorem connect_valid (hv : Vᴴ * V = 1) (ht : ∑ j, (T j)ᴴ * T j = 1) :
    Preserves a (connect a V T) :=
  adapt_valid (unlabelled_normal (link_normal hv ht))

def evolution (a : Gate E) (V : Matrix (a.space × R) α ℂ)
    (T : ι → Matrix γ (a.space × R) ℂ) (x : E) : Operation α γ :=
  unlabelled fun j => T j * (channelTail (a.U x) * V)

omit [FiniteDimensional ℝ E] [Fintype γ] [DecidableEq γ] in
theorem connect_run (x : E) (Z : Mat α) :
    (connect a V T).push (Choi a x ⊗ₖ Z) = (evolution a V T x).push Z := by
  rw [connect,adapt_call]
  exact sum_congr rfl fun j _ => feed V (T j) _ Z

theorem Experiment.circuit (hr : r₀ ≤ t₀) (ht : t₀ < s₀.length)
    (hm : a ∈ (s₀.menu t₀).choices)
    (hv : Vᴴ * V = 1) (hq : ∑ j, (T j)ᴴ * T j = 1)
    (h : Experiment s₀ β (t₀+1) (fun x => (evolution a V T x).push (X x)) Y) :
    Experiment s₀ β r₀ X Y := by
  refine .step hr ht hm (connect_valid hv hq) ?_
  simp only [connect_run]
  exact h

#print axioms connect_valid
#print axioms connect_run
#print axioms Experiment.circuit
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
