import LearnBridgeCqRelease
import LearnBridgeFockEquivalence

/-!
# Feedback exposures in the vacuum model with a finite quantum output and arbitrary records
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

namespace Field
open Feedback (Instrument)
open Joint (atom atom_norm)
open QuantumLearning.Stationary (Spectrum)
open QuantumLearning.Stationary.Wick (Receiver)
open QuantumLearning.Stationary.Wick.Readout (Budget)
open QuantumLearning.Stationary.Wick.During (Program Recorded)
open QuantumLearning.Stationary.Boson (Space vacuum transit transit_norm vacuum_norm Exposure Collected
  collected_iff prepared prepared_norm)
variable {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}

inductive Procedure (D : X → Spectrum ι M) (A : Budget ι G) (r : ℝ) :
    {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    [CompleteSpace H] → [FiniteDimensional ℂ H] →
    ℝ → (∀ x, Joint (Space (D x).Space) H) → (X → State Ω I) → Prop
  | finish {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
      {l : ℝ} (h : l ≤ r) (v : ∀ x, Joint (Space (D x).Space) H) (S : Program ι H)
      (L : Post H I) (ω : Ω) :
      Procedure D A r l v (fun x => release L ω (transit A (D x) S l r (v x)))
  | branch {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      {l b : ℝ} (hl : l ≤ b) (hr : b ≤ r) (v : ∀ x, Joint (Space (D x).Space) H)
      (S : Program ι H) {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
      [IsProbabilityMeasure ν] (B : Instrument ν H F) (K : X → Y → State Ω I)
      (hK : ∀ x, State.Bundle ν (K x))
      (tail : ∀ y, Procedure D A r b (fun x => send (B.stack y)
        (transit A (D x) S l b (v x))) (fun x => K x y)) :
      Procedure D A r l v (fun x => (hK x).mix)

namespace Procedure

theorem total (h : Procedure D A r l v Q) (ht : 0 ≤ l) (x : X) : (Q x).total = ‖v x‖^2 := by
  induction h with
  | finish h v S L ω => rw [release_total,transit_norm _ _ _ ht (ht.trans h)]
  | branch hl hr v S B K hK tail ih =>
    rw [State.Bundle.mix_total]
    simp_rw [fun y => ih y (ht.trans hl)]
    rw [B.mass,transit_norm _ _ _ ht (ht.trans hl)]

theorem coin (h : Procedure D A r l v Q) (R : Test Ω I J) :
    Exposure D A r l v (fun x => R.coin (Q x)) := by
  induction h with
  | finish h v S L ω =>
    simp_rw [Test.coin_release]
    exact .endAt h v S (R.detector L ω)
  | branch hl hr v S B K hK tail ih =>
    simp_rw [Test.coin_mix]
    exact .branch hl hr v S B (fun x => R.kernel (hK x)) ih

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ H] in
theorem bundle {v : ∀ x, Joint (Space (D x).Space) H} {l b : ℝ} (hb : 0 ≤ b) (S : Program ι H)
    (B : Instrument ν H F) (K : X → Y → State Ω I)
    (hm : ∀ x s, MeasurableSet s → StronglyMeasurable fun y => (K x y).op s)
    (tail : ∀ y, Procedure D A r b (fun x => send (B.stack y)
      (transit A (D x) S l b (v x))) (fun x => K x y)) (x : X) :
    State.Bundle ν (K x) := by
  refine ⟨hm x,?_⟩
  simp_rw [fun y => (tail y).total hb x]
  exact B.mass_integrable _

#print axioms total
#print axioms coin
#print axioms bundle


end Procedure
end Field
end Cq
end QuantumLearning.Control
