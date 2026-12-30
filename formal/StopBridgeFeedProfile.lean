import StopBridgeFeedLocal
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
variable (T : Declared.Schedules I)

theorem maximum (h : CompactMenus σ) (v : E) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Realizable σ T.paths P ∧ StopFilter.information (observe v P) = z}
      (T.value σ v) := by
  constructor
  · obtain ⟨Ω,f,P,hp,he⟩ := (Menu.optimal T h v).1
    exact ⟨Ω,f,P,Realizable.lift hp,he⟩
  rintro _ ⟨Ω,_,P,hp,rfl⟩
  exact ((benchmark T h).upper_law hp).info v

theorem profile (h : CompactMenus σ) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value σ v ≤ T.value σ w) ∧
      ((T.value σ v = 0 ∧ risks (laboratory σ T) g = ∅) ∨
       (0 < T.value σ v ∧ IsLeast (risks (laboratory σ T) g) (1 / T.value σ v) ∧
         1 / T.value σ v ∈ risks (Draw (T.simple σ)) g)) := (benchmark T h).exact g hg

theorem attain (h : CompactMenus σ) {g : E →L[ℝ] ℝ} (hv : g v = 1)
    (hp : 0 < T.value σ v) (hm : ∀ w, g w = 1 → T.value σ v ≤ T.value σ w) :
    ∃ (ι : Type) (_ : Fintype ι) (Ω : ι → Type) (_ : ∀ i, Fintype (Ω i))
      (w : ι → ℝ) (P : ∀ i, Ω i → E → ℝ) (Y : (Σ i, Ω i) → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ E + 1 ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, T.simple σ (Ω i) (P i)) ∧
      Realizable σ T.paths (mixed w P) ∧ Calibrated (mixed w P) Y g ∧
      risk (mixed w P) Y = 1 / T.value σ v := by
  obtain ⟨ι,f,Ω,d,w,P,Y,hc,hw,ht,hd,hh,hy,he⟩ := Menu.attain T h hv hp hm
  exact ⟨ι,f,Ω,d,w,P,Y,hc,hw,ht,hd,Realizable.lift hh,hy,he⟩

#print axioms maximum
#print axioms profile
#print axioms attain
end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
