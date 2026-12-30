import LearnBridgeMetricModel

/-!
# Passing from microscopic to quotient-valued estimation
-/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Calibration
namespace Geometry
universe u v
variable {X : Type u} (g : Geometry X) {R : Rule.{u,v} X}

def descends (R : Rule.{u,v} X) :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : X → Measure Ω}, R μ →
    ∀ x y, g.d x y = 0 → μ x = μ y

def observed (R : Rule.{u,v} X) : Rule.{u,v} g.Point :=
  fun {_} [_] ν => R (fun x => ν (g.model x))

theorem dist_select (q r : g.Point) : g.d (g.select q) (g.select r) = dist q r := rfl

theorem calibration (hr : g.descends R) :
    UniformCalibration R g.d ↔ UniformCalibration (g.observed R) dist := by
  constructor
  · intro h ε he
    obtain ⟨Ω,hΩ,μ,out,hμ,hR,hp⟩ := h ε he
    have hf (x : X) : μ (g.select (g.model x)) = μ x :=
      hr hR _ _ (g.select_model x)
    refine ⟨Ω,hΩ,fun q => μ (g.select q),fun ω => g.model (out ω),fun q => hμ _,?_,?_⟩
    · change R (fun x => μ (g.select (g.model x)))
      rwa [funext hf]
    intro q
    have hs (ω : Ω) : dist q (g.model (out ω)) = g.d (g.select q) (out ω) :=
      by rw [← g.dist_model,g.model_select]
    simpa only [hs] using hp (g.select q)
  intro h ε he
  obtain ⟨Ω,hΩ,ν,out,hν,hR,hp⟩ := h ε he
  refine ⟨Ω,hΩ,fun x => ν (g.model x),fun ω => g.select (out ω),fun x => hν _,hR,?_⟩
  intro x
  have hs (ω : Ω) : g.d x (g.select (out ω)) = dist (g.model x) (out ω) := by
    rw [← g.dist_model,g.model_select]
  simpa only [hs] using hp (g.model x)

#print axioms calibration

end Geometry
end QuantumLearning.Calibration
