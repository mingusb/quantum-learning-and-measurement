import StopBridgeSecantClosure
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
variable {B₁ : Blocks I E}

def Inclusion (B₀ B₁ : Blocks I E) : Prop :=
  ∀ i {α : Type} [Fintype α] [DecidableEq α] {Z : E → Mat α}, B₀ i α Z → B₁ i α Z

theorem Inclusion.program (h : Inclusion B₀ B₁) (hp : Schedules.Program B₀ Ω S X P) :
    Schedules.Program B₁ Ω S X P := by
  induction hp with
  | measure X hl hh => exact .measure X hl hh
  | process hn hg hm _ ih => exact .process hn hg hm ih
  | step i hy _ ih => exact .step i (h i hy) ih
  | report i hy ha hg _ ih => exact .report i hy (fun C he => h i (ha C he)) hg ih

theorem Inclusion.simulate (h : Inclusion B₀ B₁) (hp : Schedules.Realizable B₀ S P) :
    Schedules.Realizable B₁ S P := by
  obtain ⟨α,_,_,Z,hz,ht,hP⟩ := hp
  exact ⟨α,_,_,Z,hz,ht,h.program hP⟩

theorem Inclusion.local (h : Inclusion B₁ (Closure B₀)) (hb : Honest B₀)
    (hs : S.Finite) (hp : Schedules.Realizable B₁ S P) :
    Local B₀ S P := local_closure hb hs (h.simulate hp)

#print axioms Inclusion.program
#print axioms Inclusion.simulate
#print axioms Inclusion.local
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
