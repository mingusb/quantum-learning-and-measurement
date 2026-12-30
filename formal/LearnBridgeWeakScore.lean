import LearnBridgeWeakIterate
import LearnBridgeFockEquivalence

/-!
# Convergence of all vacuum expectations from only two-time weak convergence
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

open Boson (Tracked transit transit_norm vacuum vacuum_norm Space Exposure Collected)
open Wick.During (Hold value)
open Wick.Readout (Budget)
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Setting (send)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Ω : Type} [MeasurableSpace Ω] {A : Budget ι G} {v : Hold ι H}
    {V : ∀ x, Joint (Space (D x).Space) H} {μ : X → Measure Ω} {l c : ℝ}

theorem Kernels.score (h : Kernels D z) (A : Budget ι G)
    {f : List (Stamp ι) → ℂ} (hf : Tested f B) :
    CauchySeq (fun m => During.score A (D (z m)) f) :=
  Control.Subsequence.total _ (h.term A hf) _
    (Control.majorant_sum B (Receiver.growth M G)).summable (fun _ => During.term_bound A _ hf)

omit [CompleteSpace H] in
theorem Kernels.value (h : Kernels D z) (A : Budget ι G) (v : Hold ι H) :
    CauchySeq (fun m => During.value A (D (z m)) v) := by
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (h.score A v.tested)
  exact (Complex.continuous_re.continuousAt.tendsto.comp hL).cauchySeq

omit [CompleteSpace H] in
theorem Kernels.fixed (h : Kernels D z) (hv : Tracked D A 1 v V) (W : H →L[ℂ] F) :
    CauchySeq (fun m => ‖send W (V (z m))‖^2) := by
  have he (x) : ‖send W (V x)‖^2 = During.value A (D x) (v.push W) :=
    ((hv.push W).mass x).symm
  simp_rw [he]
  exact h.value A _

#print axioms Kernels.score
#print axioms Kernels.fixed

end Subsequence
end QuantumLearning.Stationary
