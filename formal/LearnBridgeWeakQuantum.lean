import LearnBridgeWeakScore
import LearnBridgeSeqRelease
import LearnBridgeSeqMix
import LearnBridgeSeqIntegrated
import LearnBridgeLabProcedure

/-!
# Joint trace-norm convergence for every fixed Fock output receiver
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

open Control.Cq.Subsequence
variable {I : Type} [Fintype I] [DecidableEq I] {Q : X → Control.Cq.State Ω I}

theorem Kernels.procedure [FiniteDimensional ℂ H] (hm : Kernels D z)
    (h : Control.Cq.Field.Procedure D A 1 l V Q) (hl : 0 ≤ l)
    (hp : Tracked D A l v V) (hv : ∀ x, ‖V x‖^2 ≤ c) : Uniform z Q := by
  induction h generalizing c with
  | finish hr V S L ω =>
    refine terminal _ L ω (c := c) ?_ (hm.fixed (hp.advance S hl hr))
    intro x
    rw [transit_norm _ _ _ hl (hl.trans hr)]
    exact hv x
  | @branch H F _ _ _ _ _ _ _ _ l b hb hr V S Y _ ν _ B K hK tail ih =>
    have hh (x y) :
        ‖send (B.stack y) (transit A (D x) S l b (V x))‖^2 ≤ B.weight y * c := by
      refine (B.le_weight _ y).trans ?_
      rw [transit_norm _ _ _ hl (hl.trans hb)]
      exact mul_le_mul_of_nonneg_left (hv x) (sum_nonneg fun _ _ => sq_nonneg _)
    refine mixture K hK
      (fun y => ih y (hl.trans hb) ((hp.advance S hl hb).push (B.stack y)) (fun x => hh x y))
      (B.weight_integrable.mul_const c) fun x y => ?_
    rw [(tail y).total (hl.trans hb)]
    exact hh x y

theorem Kernels.output (hm : Kernels D z) (h : Control.Cq.Field.Physical G D Q) : Half z Q := by
  refine Uniform.half ?_ h.total
  obtain ⟨H,nH,iH,cH,fH,A,u,hu,h⟩ := h
  refine hm.procedure h le_rfl (Tracked.start hu) (c := 1) (fun x => ?_)
  rw [atom_norm,vacuum_norm,hu,one_mul,one_pow]

theorem Kernels.actual (hm : Kernels D z) (h : Lab.Physical G D Q) : Integrated z Q :=
  (hm.output h.enlarge).integrated h.enlarge.total

#print axioms Kernels.procedure
#print axioms Kernels.actual

end Subsequence
end QuantumLearning.Stationary
