import LearnBridgeWeakSession
import LearnBridgeSeqObstruction
import LearnBridgeLabEscape

/-!
# The no-calibration direction of the spectral escape criterion via Wick subsequences
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Subsequence
open Calibration.Subsequence Wick
open scoped Classical
variable {X ι : Type} [Fintype ι] {M G B : ℝ}
  {D : X → Spectrum ι M} {z : ℕ → X} {k n : ℕ}

open Calibration
open Wick.Readout (Tuning)
open Wick.During (operational operational_symm operational_triangle)
variable {r : ℝ}

theorem compact (G : ℝ) (D : X → Spectrum ι M) : CompactLaws (Lab.experiments G D) := by
  intro z
  obtain ⟨φ,hφ,hm⟩ := extract D z
  exact ⟨φ,hφ,fun _ _ _ h => hm.session h⟩

theorem covered (h : UniformCalibration (Lab.experiments G D) (Lab.distance G D)) :
    Covered (Lab.distance G D) :=
  (compact G D).necessary h (Lab.geometry G D).symm (Lab.geometry G D).triangle

theorem escape [Nonempty X] [Nonempty ι] (D : X → Spectrum ι M) (hg : 0 < G) (hr : 0 < r) :
    UniformCalibration (Lab.experiments G D) (Lab.distance G D) ↔ Escape D r := by
  let T := Tuning.fixed M hg
  have hc := During.questions T D
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have hb := covered h
    rw [Lab.distance_law] at hb
    exact T.escape_of_bounded hr hb hc
  rw [Lab.distance_law]
  exact (Lab.includes T D).sufficient ((T.binary_iff hr hc
    (fun x y => (During.operational_le G D x y).trans (eventDistance_le _ _ _))).mpr h)

#print axioms compact
#print axioms escape

end Subsequence
end QuantumLearning.Stationary
