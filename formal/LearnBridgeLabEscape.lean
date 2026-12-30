import LearnBridgeLabProduct
import LearnBridgeMetricTranscript

/-!
# Uniform learning in the operational half-trace metric for bounded receiver policies
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Lab
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Readout (Detector)
open Control.Feedback (Instrument)
open Control.Setting (send)
open Control.Cq (State Test Post release)
open Wick (Receiver)
open Wick.Readout (Budget Tuning Setup Levels)
open Wick.During (Program Recorded)
open Boson (Space vacuum transit Exposure Collected prepared)
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}
    {μ : X → Measure Ω} {ν : Measure Y} {n d : ℕ}

open Calibration
open Wick.During (operational operational_nonneg operational_symm operational_triangle)

theorem distance_law (G : ℝ) (D : X → Spectrum ι M) :
    distance G D = operational G D := by
  funext x y
  rw [distance_exact,Boson.distance_exact,Boson.operational_exact]

theorem distance_self (G : ℝ) (D : X → Spectrum ι M) (x : X) : distance G D x x = 0 := by
  rw [distance_law]
  apply le_antisymm _ (operational_nonneg _ _ _ _)
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨Ω,hΩ,μ,s,h,hs,rfl⟩)
  · exact le_rfl
  simp

def geometry (G : ℝ) (D : X → Spectrum ι M) : Geometry X where
  d := distance G D
  nonneg := by rw [distance_law]; exact operational_nonneg _ _
  self := distance_self G D
  symm := by rw [distance_law]; exact operational_symm _ _
  triangle := by rw [distance_law]; exact operational_triangle _ _

theorem Observed.invariant (h : Observed G D μ) {x y : X} (he : distance G D x y = 0) :
    μ x = μ y := by
  have hx := h.probability x
  have hy := h.probability y
  rw [distance_law] at he
  refine Measure.ext fun s hs => ?_
  have hh := (h.enlarge.bound x y hs).trans_eq he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (sub_eq_zero.mp (abs_nonpos_iff.mp hh))

theorem Session.invariant (h : Session G D μ) {x y : X} (he : distance G D x y = 0) :
    μ x = μ y := by
  induction h with
  | start ν => rfl
  | observe h => exact h.invariant he
  | randomize old K ih => simp only [ih]
  | adaptive old K h ih =>
    have hk : K x = K y := Kernel.ext fun ω => (h ω).invariant he
    simp only [ih,hk]

theorem escape [Nonempty X] [Nonempty ι] (D : X → Spectrum ι M) (hg : 0 < G) (hr : 0 < r) :
    UniformCalibration (experiments G D) (distance G D) ↔ Escape D r := by
  let T := Tuning.fixed M hg
  rw [distance_law]
  exact Wick.During.criterion hr (Wick.During.questions T D)
    (fun x y => (Wick.During.operational_le G D x y).trans (Wick.eventDistance_le _ _ _))
    (operational_symm G D) (operational_triangle G D)
    (includes T D) (fun h => Session.enlarge h T)

theorem metric_escape [Nonempty X] [Nonempty ι] (D : X → Spectrum ι M)
    (hg : 0 < G) (hr : 0 < r) :
    UniformCalibration ((geometry G D).observed (experiments G D)) dist ↔ Escape D r :=
  ((geometry G D).calibration (R := experiments G D)
    (fun {_} [_] {_} h _ _ he => Session.invariant h he)).symm.trans (escape D hg hr)

#print axioms Session.invariant
#print axioms escape
#print axioms metric_escape

end Lab
end QuantumLearning.Stationary
