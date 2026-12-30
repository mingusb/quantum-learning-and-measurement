import LearnBridgeSession

/-!
# Appending a fresh independent transcript to any preceding history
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

variable {ν : Z → Measure Y}

def appendKernel (Ω : Type) [MeasurableSpace Ω] (P : Measure Y) [IsProbabilityMeasure P] :=
  Kernel.id.prod (Kernel.const Ω P)

instance (Ω : Type) [MeasurableSpace Ω] (P : Measure Y) [IsProbabilityMeasure P] :
    IsMarkovKernel (appendKernel Ω P) := by
  unfold appendKernel
  infer_instance

theorem appendKernel_apply (P : Measure Y) [IsProbabilityMeasure P] (ω : Ω) :
    appendKernel Ω P ω = P.map (Prod.mk ω) := by
  simp only [appendKernel,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod]

theorem appendKernel_comp (P : Measure Y) [IsProbabilityMeasure P] (Q : Measure Ω) :
    appendKernel Ω P ∘ₘ Q = Q.prod P := by
  refine Measure.ext fun s hs => ?_
  rw [Feedback.comp_apply _ _ hs,Measure.prod_apply hs]
  refine lintegral_congr fun ω => ?_
  rw [appendKernel_apply,Measure.map_apply (by fun_prop) hs]

structure Fresh (T : ℝ) (M : Z → Device.{u} a) (ν : Z → Measure Y) : Prop where
  norm : ∀ x, IsProbabilityMeasure (ν x)
  append : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Z → Measure Ω), Session T M μ →
    Session T M (fun x => (μ x).prod (ν x))

theorem Observed.fresh (h : Observed T M ν) : Fresh T M ν where
  norm := h.enlarge.probability
  append {Ω} _ μ hμ := by
    have : ∀ x, IsProbabilityMeasure (ν x) := h.enlarge.probability
    simp_rw [← appendKernel_comp]
    refine .adaptive hμ (fun x => appendKernel Ω (ν x)) ?_
    intro ω
    simp_rw [appendKernel_apply]
    exact h.relabel (by fun_prop)

theorem Fresh.fixed (P : Measure Y) [IsProbabilityMeasure P] :
    Fresh T M (fun _ => P) where
  norm _ := inferInstance
  append {Ω} _ μ hμ := by
    simp_rw [← appendKernel_comp]
    exact .randomize hμ (appendKernel Ω P)

theorem Fresh.session (h : Fresh T M ν) : Session T M ν := by
  have : ∀ x, IsProbabilityMeasure (ν x) := h.norm
  let Q := Measure.dirac ()
  have hh : Session T M (fun _ => Q) := .start Q
  have he (x : Z) : ((Q.prod (ν x)).map Prod.snd) = ν x := Measure.snd_prod
  simpa only [he] using (h.append _ hh).relabel measurable_snd

#print axioms Observed.fresh
#print axioms Fresh.session

end Actual
end Spin
end QuantumLearning.Control
