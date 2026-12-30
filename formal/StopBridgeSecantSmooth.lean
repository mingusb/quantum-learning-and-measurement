import StopBridgeSecantChoi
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

variable {T V : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : T → ℝ → V}
variable [Nonempty α] {s : Settings E α T}
def JointlySmooth (s : Settings E α T) :=
  ∃ D : T → E → E →L[ℝ] Mat α,
    (∀ᶠ x in 𝓝 (0:E), ∀ w, HasFDerivAt (s.U w) (D w x) x) ∧
    (∀ w, ContinuousAt (fun p : T × E => s.U p.1 p.2) (w,0)) ∧
    (∀ w, ContinuousAt (fun p : T × E => D p.1 p.2) (w,0))

omit [Nonempty α] [CompactSpace T] [Nonempty T] [FiniteDimensional ℝ E] in
theorem JointlySmooth.curves (h : JointlySmooth s) (v : E) :
    ∃ G : T → ℝ → Mat α, SmoothFamily (fun w t => s.U w (t • v)) G := by
  obtain ⟨D,hd,hu,hD⟩ := h
  let L := fun p : T × ℝ => (p.1,p.2 • v)
  have hl : Continuous L := continuous_fst.prodMk (continuous_snd.smul continuous_const)
  have hz (w : T) : L (w,0) = (w,0) := by simp [L]
  refine ⟨fun w t => D w (t • v) v,?_,?_,?_⟩
  · have he : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      have hh : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
      simpa only [zero_smul] using hh.tendsto 0
    filter_upwards [he.eventually hd] with t ht
    have hs : HasDerivAt (fun r : ℝ => r • v) v t := by
      simpa using (hasDerivAt_id' t).smul_const v
    exact fun w => (ht w).comp_hasDerivAt t hs
  · intro w
    have hh := hu w
    rw [← hz] at hh
    exact hh.comp (f:=L) hl.continuousAt
  intro w
  have hh := hD w
  rw [← hz] at hh
  exact (hh.comp (f:=L) hl.continuousAt).clm_apply continuousAt_const

theorem JointlySmooth.regular (h : JointlySmooth s) (v : E) : Regular s.menu v := by
  obtain ⟨G,hG⟩ := h.curves v
  exact regular_of_curves hG

#print axioms JointlySmooth.curves
#print axioms JointlySmooth.regular
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
