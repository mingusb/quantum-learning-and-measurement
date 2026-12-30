import StopBridgeSecantInclusion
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
variable (T : Declared.Schedules I)
def broad (B : Blocks I E) (T : Declared.Schedules I) : Procedures E :=
  fun _ _ P => Schedules.Realizable B T.paths P

theorem broad_benchmark (h : CompactMenus σ) (hl : Inclusion (Flexible σ) B₀)
    (hu : Inclusion B₀ (Closure (Flexible σ))) :
    Benchmark (T.simple σ) (broad B₀ T) (T.attainable σ) (T.value σ) := by
  refine ⟨(T.flexible σ).toSupports,(T.flexible σ).realized,?_,?_⟩
  · intro Ω _ P hp
    exact hl.simulate ((benchmark T h.all).allows hp)
  intro Ω _ P hp
  exact local_bound T h.all (hu.local (honest (flexible_bound σ)) T.finite hp)

theorem broad_maximum (h : CompactMenus σ) (hl : Inclusion (Flexible σ) B₀)
    (hu : Inclusion B₀ (Closure (Flexible σ))) (v : E) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Schedules.Realizable B₀ T.paths P ∧ StopFilter.information (observe v P) = z}
      (T.value σ v) := by
  constructor
  · obtain ⟨Ω,_,P,hp,he⟩ := (optimal T h v).1
    exact ⟨Ω,_,P,hl.simulate hp,he⟩
  rintro _ ⟨Ω,_,P,hp,rfl⟩
  exact ((broad_benchmark T h hl hu).upper_law hp).info v

theorem broad_profile (h : CompactMenus σ) (hl : Inclusion (Flexible σ) B₀)
    (hu : Inclusion B₀ (Closure (Flexible σ))) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value σ v ≤ T.value σ w) ∧
      ((T.value σ v = 0 ∧ risks (broad B₀ T) g = ∅) ∨
       (0 < T.value σ v ∧ IsLeast (risks (broad B₀ T) g) (1 / T.value σ v) ∧
         1 / T.value σ v ∈ risks (Draw (T.simple σ)) g)) :=
  (broad_benchmark T h hl hu).exact g hg

#print axioms broad_benchmark
#print axioms broad_maximum
#print axioms broad_profile
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
