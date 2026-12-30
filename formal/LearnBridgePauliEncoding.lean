import LearnBridgeCqRecordMix
import LearnBridgePauliObserved

/-!
# Measurable outcomes can be returned in a two-level register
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

open Cq.Register (encoded encoding mix strong read_encoded)
variable {s : Set Ω}

theorem Measured.encoded_state (h : Measured M r d n l v μ) (hs : MeasurableSet s) :
    Procedure M r d n l v (fun x => encoded (μ x) s) := by
  induction h with
  | finish hd h v S B =>
    simp_rw [← encoding B hs]
    exact .finish hd h v S _ _
  | @branch H F _ _ _ _ _ _ _ _ hd n l b hl hr v S Y _ ν _ B K tail ih =>
    let R (x : Z) (y : Y) := encoded (K x y) s
    have hR : ∀ x, Cq.State.Bundle ν (R x) :=
      Cq.Procedure.bundle S.system B R (fun x => strong (K x) hs) (fun y => (ih y).enlarge)
    have he (x : Z) : encoded (K x ∘ₘ ν) s = (hR x).mix :=
      (mix (K x) (hR x) hs (fun y => (tail y).enlarge.finite x)).symm
    simp_rw [he]
    exact .branch hd hl hr v S B R hR ih

theorem Observed.encoded_state (h : Observed T M μ) (hs : MeasurableSet s) :
    Physical T M (fun x => encoded (μ x) s) := by
  obtain ⟨H,hH,hI,hC,hF,d,n,u,hu,h⟩ := h
  exact ⟨H,hH,hI,hC,hF,d,n,u,hu,h.encoded_state hs⟩

theorem Observed.bound (h : Observed T M μ) (hs : MeasurableSet s) (ha : 0 < a) (hT : 0 ≤ T) :
    |(μ x).real s - (μ y).real s| ≤ distance T M x y := by
  have he := h.encoded_state hs
  have hp := he.enlarge.total
  have ht := Cq.Register.read.le_half _ _ ((hp x).trans (hp y).symm)
  rw [read_encoded,read_encoded] at ht
  exact ht.trans (he.le x y ha hT)

#print axioms Measured.encoded_state
#print axioms Observed.bound

end Actual
end Spin
end QuantumLearning.Control
