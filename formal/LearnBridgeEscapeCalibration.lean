import LearnBridgeReceiverRecords

/-!
# Local spectral mass for all measurable final records with classical adaptation
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

open QuantumLearning.Control.Readout (Detector effect)
open QuantumLearning.Control (majorant majorant_sum)
open Calibration

variable {G : ℝ} {X : Type} {D : X → Spectrum ι M} {P Q : Spectrum ι M} {r : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

open Readout

theorem event_four {p : ℕ} {d : ℝ} (G : ℝ) (h : P.Close Q p d) (hp : 1 ≤ p)
    (hd : 0 ≤ d) : eventDistance G P Q ≤ Receiver.scale p M G * d :=
  (eventDistance_le _ _ _).trans (metric_four G h hp hd)

theorem event_covered (D : X → Spectrum ι M) (hG : 0 < G) (hr : 0 < r) :
    Covered (fun x y => eventDistance G (D x) (D y)) ↔ Escape D r :=
  (Tuning.fixed M hG).covered_iff hr ((Tuning.fixed M hG).test_le D)
    (fun _ _ => eventDistance_le _ _ _)

variable [Nonempty X] [Nonempty ι]

theorem binary_escape (T : Tuning M G) (D : X → Spectrum ι M) (hr : 0 < r) :
    Calibrates (T.settings D) (fun x y => eventDistance G (D x) (D y)) ↔ Escape D r :=
  T.binary_iff hr (T.test_le D) (fun _ _ => eventDistance_le _ _ _)

theorem escape (T : Tuning M G) (D : X → Spectrum ι M) (hr : 0 < r) :
    UniformCalibration (experiments T D) (fun x y => eventDistance G (D x) (D y)) ↔
      Escape D r :=
  T.adaptive_iff hr (T.test_le D) (fun _ _ => eventDistance_le _ _ _)
    (fun _ _ => eventDistance_symm _ _ _) (fun _ _ _ => eventDistance_triangle _ _ _ _)
    (experiments_regular T D) (experiments_include T D)

theorem escape_class (D : X → Spectrum ι M) (hG : 0 < G) (hr : 0 < r) :
    UniformCalibration (experiments (Tuning.fixed M hG) D)
      (fun x y => eventDistance G (D x) (D y)) ↔ Escape D r :=
  escape _ D hr

#print axioms event_four
#print axioms event_covered
#print axioms binary_escape
#print axioms escape_class

end Wick
end QuantumLearning.Stationary
