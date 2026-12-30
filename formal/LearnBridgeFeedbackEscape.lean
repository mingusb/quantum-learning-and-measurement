import LearnBridgeExposureRecords

/-!
# Local spectral mass for arbitrary internal instruments and adaptive preparations
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}
open Readout (Budget)
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex small_comp)
open Control.Probe (Op)
variable {I : Type} [Fintype I]

open ProbabilityTheory Calibration
open Control.Feedback (comp_apply real_integrable real_integral mix_vanishing)
variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {A : Budget ι G} {μ : X → Measure Ω} {ν : Measure Y}

open Readout

variable [Nonempty X] [Nonempty ι] {T : Tuning M G} {r : ℝ}

theorem criterion {R : Rule.{0,0} X} {δ : X → X → ℝ}
    (hr : 0 < r) (hc : Contractive (T.settings D) δ)
    (hu : ∀ x y, δ x y ≤ metric G (D x) (D y))
    (hs : ∀ x y, δ x y = δ y x)
    (ht : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hi : Includes R (T.settings D))
    (hp : ∀ {Y : Type} [MeasurableSpace Y] {μ : X → Measure Y}, R μ → Protocol T D μ) :
    UniformCalibration R δ ↔ Escape D r := by
  refine ⟨fun h => T.escape_of_bounded hr (necessary (T := T) (D := D) ?_ hs ht) hc,
    fun h => hi.sufficient ((T.binary_iff hr hc hu).mpr h)⟩
  intro ε he
  obtain ⟨Y,mY,μ,f,hμ,hR,hf⟩ := h ε he
  exact ⟨Y,mY,μ,f,hμ,hp hR,hf⟩

theorem escape (T : Tuning M G) (D : X → Spectrum ι M) (hr : 0 < r) :
    UniformCalibration (experiments T D) (operational G D) ↔ Escape D r :=
  criterion hr (questions T D)
    (fun x y => (operational_le G D x y).trans (eventDistance_le _ _ _))
    (operational_symm G D) (operational_triangle G D)
    (includes T D) (fun h => h)

theorem escape_class (D : X → Spectrum ι M) (hg : 0 < G) (hr : 0 < r) :
    UniformCalibration (experiments (Tuning.fixed M hg) D) (operational G D) ↔
      Escape D r :=
  escape _ D hr

theorem escape_global (T : Tuning M G) (D : X → Spectrum ι M) (hr : 0 < r) :
    UniformCalibration (experiments T D) (fun x y => distance G (D x) (D y)) ↔
      Escape D r :=
  criterion hr (fun q x y => setup_le (T.test q.1 q.2) id (D x) (D y))
    (fun x y => (operational_le G id (D x) (D y)).trans (eventDistance_le _ _ _))
    (fun x y => operational_symm G id (D x) (D y))
    (fun x y z => operational_triangle G id (D x) (D y) (D z))
    (includes T D) (fun h => h)

theorem escape_upper (T : Tuning M G) (D : X → Spectrum ι M) (hr : 0 < r) :
    UniformCalibration (experiments T D) (fun x y => eventDistance G (D x) (D y)) ↔
      Escape D r :=
  criterion hr (T.test_le D) (fun _ _ => eventDistance_le _ _ _)
    (fun _ _ => eventDistance_symm _ _ _) (fun _ _ _ => eventDistance_triangle _ _ _ _)
    (includes T D) (fun h => h)

#print axioms criterion
#print axioms escape_class
#print axioms escape_global
#print axioms escape_upper

end During
end Wick
end QuantumLearning.Stationary
