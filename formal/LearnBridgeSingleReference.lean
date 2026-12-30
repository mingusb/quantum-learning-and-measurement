import LearnBridgeSingleClock

/-!
# Finite reference rules for the instrument densities
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

open Feedback (Instrument outgoing)
open Cq (Post)
open Readout (Detector)
open ProbabilityTheory
universe u
variable {Z : Type*} {M : Z → Device.{u} a} {d n : ℕ}
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I : Type} [Fintype I] [DecidableEq I]
    {P : Z → Cq.State Ω I} {μ : Z → Measure Ω}
    [FiniteDimensional ℂ H] {v : ∀ x, Joint (M x).E (Q H)}
variable (x y z : Z)

namespace Single
open Register (place select)
open Volterra (evolve evolve_intertwine)
open Joint (interaction interaction_generator)
open Setting (send_atom)
open Probe (coin coin_bounds)
open Readout (effect reduced)
variable (isY nextY pos imag : Bool) (C : Clock)

open QuantumLearning.ProductTest (Law)
variable {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

def law (p : Lottery J) : Law J := ⟨p.weight,p.nonneg,p.total⟩

def reference (p : Lottery J) := Calibration.record (law p)

instance probability (p : Lottery J) : IsProbabilityMeasure (reference p) :=
  inferInstanceAs (IsProbabilityMeasure (Calibration.record (law p)))

theorem reference_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : Lottery J) (f : J → V) :
    (∫ j, f j ∂reference p) = p.average f := by
  unfold reference Calibration.record
  rw [integral_sum_measure (show Integrable f (reference p) from Integrable.of_finite),tsum_fintype]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal ((law p).pos j)]
  rfl

def fair : Lottery Bool :=
  ⟨fun _ => 1/2,fun _ => by norm_num,by norm_num⟩

theorem fair_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : Bool → V) :
    (∫ j, f j ∂reference fair) = ((1:ℝ)/2) • (f true + f false) := by
  rw [reference_integral,Lottery.average,Fintype.sum_bool,smul_add]
  rfl

def discreteKernel (μ : J → Measure Ω) : Kernel J Ω :=
  ⟨μ,measurable_of_countable μ⟩

theorem evaluateKernel (p : Lottery J) (μ : J → Measure Ω) (hm : ∀ j, IsFiniteMeasure (μ j))
    {s : Set Ω} (hs : MeasurableSet s) :
    (discreteKernel μ ∘ₘ reference p).real s = p.average (fun j => (μ j).real s) :=
  (Feedback.real_integral _ _ hs hm).symm.trans (reference_integral p _)

#print axioms reference_integral
#print axioms evaluateKernel

end Single
end Actual
end Spin
end QuantumLearning.Control
