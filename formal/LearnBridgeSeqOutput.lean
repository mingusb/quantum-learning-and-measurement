import LearnBridgeSeqRelease
import LearnBridgeSeqMix
import LearnBridgeSeqFixed
import LearnBridgePauliProcedure

/-!
# Trace norm Cauchy for every fixed finite quantum policy with arbitrary records
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh
open scoped Classical
universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open Stationary.Boson (divisor shrink shrink_small shrink_cancel)
open Stationary.Boson.Dilation (Cell Register store recover)
open Probe Setting Readout Volterra Joint Feedback
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {l b t r c : ℝ}
variable {v : ∀ x, Joint (M x).E H}

open Cq.Subsequence
variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {Q : X → Cq.State Ω I}

theorem Moments.procedure [FiniteDimensional ℂ H] (hm : Moments T M z)
    (ha : 0 < a) (ht : 0 ≤ T) (h : Cq.Procedure M T l v Q) (hl : 0 ≤ l)
    (hp : Tracked M l v) (hv : ∀ x, ‖v x‖^2 ≤ c) : Uniform z Q := by
  induction h generalizing c with
  | finish hr v S L ω =>
    refine terminal _ L ω (c := c) ?_ ((hp.advance S hl hr).fixed hm ha ht)
    intro x
    rw [outgoing_norm _ _ hr]
    exact hv x
  | @branch H G _ _ _ _ _ _ _ _ l b hb hr v S Y _ ν _ B K hK tail ih =>
    have hh (x y) :
        ‖send (B.stack y) (outgoing (M x).bath S l b (v x))‖^2 ≤ B.weight y * c := by
      refine (B.le_weight _ y).trans ?_
      rw [outgoing_norm _ _ hb]
      exact mul_le_mul_of_nonneg_left (hv x) (sum_nonneg fun _ _ => sq_nonneg _)
    refine mixture K hK
      (fun y => ih y (hl.trans hb) ((hp.advance S hl hb).push (B.stack y)) (fun x => hh x y))
      (B.weight_integrable.mul_const c) fun x y => ?_
    rw [(tail y).total]
    exact hh x y

theorem Moments.output (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T)
    (h : Cq.Physical T M Q) : Half z Q := by
  refine Uniform.half ?_ h.total
  obtain ⟨H,nH,iH,cH,fH,u,hu,h⟩ := h
  refine hm.procedure ha ht h le_rfl (Tracked.start hu) (c := 1) (fun x => ?_)
  rw [atom_norm,Bath.unit,hu,one_mul,one_pow]

theorem Moments.actual (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T)
    (h : Spin.Actual.Physical T M Q) : Half z Q := hm.output ha ht h.enlarge

#print axioms Moments.procedure
#print axioms Moments.actual

end Subsequence
end QuantumLearning.Control
