import LearnBridgeSessionProduct

/-!
# Product and finite tuple laws generated from independent transcripts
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

theorem Fresh.prod (h : Fresh T M μ) (k : Fresh T M ν) :
    Fresh T M (fun x => (μ x).prod (ν x)) where
  norm x := by
    have := h.norm x
    have := k.norm x
    infer_instance
  append {W} _ ρ hρ := by
    have : ∀ x, IsProbabilityMeasure (μ x) := h.norm
    have : ∀ x, IsProbabilityMeasure (ν x) := k.norm
    have he (x : Z) := (measurePreserving_prodAssoc (ρ x) (μ x) (ν x)).map_eq
    simp_rw [← he]
    exact (k.append _ (h.append _ hρ)).relabel MeasurableEquiv.prodAssoc.measurable

theorem Fresh.map (h : Fresh T M μ) {f : Ω → Y} (hf : Measurable f) :
    Fresh T M (fun x => (μ x).map f) where
  norm x := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr (h.norm x)
  append {W} _ ρ hρ := by
    have : ∀ x, IsProbabilityMeasure (μ x) := h.norm
    have he (x : Z) := Measure.map_prod_map (ρ x) (μ x) measurable_id hf
    simp only [Measure.map_id] at he
    simp_rw [he]
    exact (h.append _ hρ).relabel (by fun_prop)

open Calibration ProductTest
variable [Fintype Ω] [MeasurableSingletonClass Ω]

theorem mass (P : Law Ω) (ω : Ω) :
    record P {ω} = ENNReal.ofReal (P.p ω) := by
  classical
  rw [record_apply _ (measurableSet_singleton _)]
  simp [Law.avg,Set.indicator]

theorem prepend (P : Fin (n+1) → Law Ω) :
    record (cube P) =
    ((record (P 0)).prod (record (cube (fun i : Fin n => P i.succ)))).map
      (Fin.consEquiv (fun _ : Fin (n+1) => Ω)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Ω)
  refine Measure.ext_of_singleton fun w => ?_
  have hs : e ⁻¹' {w} = {w 0} ×ˢ {fun i : Fin n => w i.succ} := by
    ext ⟨x,y⟩
    change e (x,y) = w ↔ x = w 0 ∧ y = fun i : Fin n => w i.succ
    rw [← e.eq_symm_apply]
    exact Prod.ext_iff
  rw [mass,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    hs,Measure.prod_prod,mass,mass,← ENNReal.ofReal_mul (Law.pos _ _)]
  simp only [cube,Fin.prod_univ_succ]

#print axioms Fresh.prod
#print axioms prepend

end Actual
end Spin
end QuantumLearning.Control
