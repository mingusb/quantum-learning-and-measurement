import LearnBridgeCqRelease

/-!
# Adaptive bounded exposures returning classical records and quantum systems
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

open Feedback (Instrument outgoing outgoing_norm)
open Joint (atom atom_norm)
universe u
variable {X : Type*} {a T l b r : ℝ}
    {M : X → Device.{u} a}
    {v : ∀ x, Joint (M x).E H}
    {Q : X → State Ω I}

inductive Procedure (M : X → Device.{u} a) (r : ℝ) :
    {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    [CompleteSpace H] → [FiniteDimensional ℂ H] →
    ℝ → (∀ x, Joint (M x).E H) → (X → State Ω I) → Prop
  | finish {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
      {l : ℝ} (h : l ≤ r) (v : ∀ x, Joint (M x).E H) (S : Bath H 1)
      (L : Post H I) (ω : Ω) :
      Procedure M r l v (fun x => release L ω (outgoing (M x).bath S l r (v x)))
  | branch {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      {l b : ℝ} (hl : l ≤ b) (hr : b ≤ r) (v : ∀ x, Joint (M x).E H)
      (S : Bath H 1) {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
      [IsProbabilityMeasure ν] (B : Instrument ν H F) (K : X → Y → State Ω I)
      (hK : ∀ x, State.Bundle ν (K x))
      (tail : ∀ y, Procedure M r b (fun x => send (B.stack y)
        (outgoing (M x).bath S l b (v x))) (fun x => K x y)) :
      Procedure M r l v (fun x => (hK x).mix)

namespace Procedure

theorem total (h : Procedure M r l v Q) (x : X) : (Q x).total = ‖v x‖^2 := by
  induction h with
  | finish h v S L ω => rw [release_total,outgoing_norm _ _ h]
  | branch hl hr v S B K hK tail ih =>
    rw [State.Bundle.mix_total]
    simp_rw [ih]
    rw [B.mass,outgoing_norm _ _ hl]

theorem coin (h : Procedure M r l v Q) (D : Test Ω I J) :
    Feedback.Tree M r l v (fun x => D.coin (Q x)) := by
  induction h with
  | finish h v S L ω =>
    simp_rw [Test.coin_release]
    exact .endAt h v S (D.detector L ω)
  | branch hl hr v S B K hK tail ih =>
    simp_rw [Test.coin_mix]
    exact .branch hl hr v S B (fun x => D.kernel (hK x)) ih

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ H] in
theorem bundle {v : ∀ x, Joint (M x).E H} {l b : ℝ} (S : Bath H 1)
    (B : Instrument ν H F) (K : X → Y → State Ω I)
    (hm : ∀ x s, MeasurableSet s → StronglyMeasurable fun y => (K x y).op s)
    (tail : ∀ y, Procedure M r b (fun x => send (B.stack y)
      (outgoing (M x).bath S l b (v x))) (fun x => K x y)) (x : X) :
    State.Bundle ν (K x) := by
  refine ⟨hm x,?_⟩
  simp_rw [fun y => (tail y).total x]
  exact B.mass_integrable _

#print axioms total
#print axioms coin
#print axioms bundle

end Procedure
end Cq
end QuantumLearning.Control
