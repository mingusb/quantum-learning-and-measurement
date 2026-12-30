import StopBridgeSecantCompact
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
/-- Block outputs described by exact implementation on every finite
set of parameter values. The implementation may depend on the set. -/
def Closure (B : Blocks I E) : Blocks I E :=
  fun i α _ _ Y => ∀ (J : Type) [Fintype J] (ρ : J → E), sampled B ρ i α (Y ∘ ρ)

theorem Honest.closure (hb : Honest B₀) : Honest (Closure B₀) := by
  intro i β _ _ Y hy
  constructor
  · intro x
    obtain ⟨Z,hz,he⟩ := hy Unit (fun _ => x)
    rw [show Y x = Z x from congrFun he ()]
    exact (hb i hz).1 x
  intro x
  obtain ⟨Z,hz,he⟩ := hy Unit (fun _ => x)
  rw [show Y x = Z x from congrFun he ()]
  exact (hb i hz).2 x

theorem sampled_closure [Fintype J] (ρ : J → E) :
    sampled (Closure B₀) ρ = sampled B₀ ρ := by
  funext i α hα dα Z
  apply propext
  constructor
  · rintro ⟨Y,hy,rfl⟩
    exact hy J ρ
  rintro ⟨Y,hy,rfl⟩
  exact ⟨Y,fun _ _ _ => ⟨Y,hy,rfl⟩,rfl⟩

theorem local_closure (hb : Honest B₀) (hs : S.Finite)
    (h : Schedules.Realizable (Closure B₀) S P) : Local B₀ S P := by
  intro J _ ρ
  have hh := simulate hb.closure hs h ρ
  rw [sampled_closure] at hh
  obtain ⟨α,_,_,Z,hz,ht,hp⟩ := hh
  obtain ⟨Q,hq,he⟩ := lift hp (X:=fun _ => Z) rfl
  exact ⟨Q,⟨α,_,_,Z,hz,ht,hq⟩,he⟩

#print axioms Honest.closure
#print axioms sampled_closure
#print axioms local_closure
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
