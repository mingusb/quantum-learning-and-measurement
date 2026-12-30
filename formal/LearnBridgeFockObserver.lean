import LearnBridgeFockResponse
import LearnBridgeOperationalSpectrum

/-!
# Measuring the final accessible register in the vacuum model
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)
open Wick
variable {ι : Type} [Fintype ι] {M G : ℝ}
    (P : Spectrum ι M) (R : Receiver ι H G)
open QuantumLearning.Control.Readout (Detector effect reduced reduced_effect two two_effect)
variable {Ω : Type} [MeasurableSpace Ω] {X : Type} (D : X → Spectrum ι M)

theorem observed_response : reduced (prepared P R) R.observe = (R.response P).re :=
  congrArg Complex.re (vacuum_response P R)

theorem prepared_event (W : H →L[ℂ] F) (hw : ‖W‖ ≤ 1) :
    prepared P (R.observeEvent W hw) = prepared P R :=
  tendsto_nhds_unique (strong_vacuum P (R.observeEvent W hw)) (strong_vacuum P R)

theorem event_response (W : H →L[ℂ] F) (hw : ‖W‖ ≤ 1) :
    ‖send W (prepared P R)‖^2 = ((R.observeEvent W hw).response P).re := by
  rw [← observed_response,prepared_event,← reduced_effect]
  rfl

theorem detector_apply (L : Detector Ω H F) {s : Set Ω} (hs : MeasurableSet s) :
    (L.localLaw (prepared P R)).real s =
      ((R.observeEvent (L.branch s) (L.small hs)).response P).re := by
  rw [Measure.real,L.local_apply _ hs,ENNReal.toReal_ofReal (sq_nonneg _),event_response _ _ _
    (L.small hs)]

theorem detector_prob (L : Detector Ω H F) (hi : ‖R.input‖ = 1) :
    IsProbabilityMeasure (L.localLaw (prepared P R)) where
  measure_univ := by rw [L.local_univ,prepared_norm,hi,one_pow,ENNReal.ofReal_one]

theorem observer [FiniteDimensional ℂ H] (L : Detector Ω H F) (hi : ‖R.input‖ = 1) :
    Observed G D (fun x => L.localLaw (prepared (D x) R)) :=
  ⟨fun x => detector_prob (D x) R L hi,H,F,_,_,_,inferInstance,_,_,_,R,L,hi,
    fun x _ hs => detector_apply (D x) R L hs⟩

theorem recorded [FiniteDimensional ℂ H] (L : Detector Ω H F) (hi : ‖R.input‖ = 1) :
    During.Recorded G D (fun x => L.localLaw (prepared (D x) R)) :=
  During.final_record (observer R D L hi)

#print axioms event_response
#print axioms recorded

end Boson
end QuantumLearning.Stationary
