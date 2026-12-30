import StopBridgeOrderedExperiment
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
def controls (σ : I → Segment E) : Blocks I E :=
  fun i β _ _ Y => Flexible σ i β Y ∨
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (Z : Mat α),
      Z.PosSemidef ∧ Z.trace = 1 ∧ Experiment (σ i) β 0 (fun _ => Z) Y

theorem includes (σ : I → Segment E) : Inclusion (Flexible σ) (controls σ) :=
  by
    intro i α _ _ Z h
    exact Or.inl h

theorem covered (σ : I → Segment E) : Inclusion (controls σ) (Closure (Flexible σ)) := by
  intro i β _ _ Y hy
  rcases hy with h | ⟨α,_,_,Z,hZ,ht,he⟩
  · exact fun _ _ _ => ⟨Y,h,rfl⟩
  · exact Fits.closed (he.fits (fun _ => hZ)) hZ ht

variable (T : Declared.Schedules I)

theorem maximum (h : CompactMenus σ) (v : E) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Schedules.Realizable (controls σ) T.paths P ∧ StopFilter.information (observe v P) = z}
      (T.value σ v) := broad_maximum T h (includes σ) (covered σ) v

theorem profile (h : CompactMenus σ) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value σ v ≤ T.value σ w) ∧
      ((T.value σ v = 0 ∧ risks (broad (controls σ) T) g = ∅) ∨
       (0 < T.value σ v ∧ IsLeast (risks (broad (controls σ) T) g) (1 / T.value σ v) ∧
         1 / T.value σ v ∈ risks (Draw (T.simple σ)) g)) :=
  broad_profile T h (includes σ) (covered σ) g hg

#print axioms covered
#print axioms maximum
#print axioms profile
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
