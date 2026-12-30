import StopBridgeCapacityBound
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
open MeasurablePolicy MeasureTheory
open QuantumLearning.Reset.Reuse.Records
variable {M : Report (Entry D A)} {Q : M.events.X → Ω → Θ → ℝ}
open Phase.Certification.Integrated.Cuts
open Phase.Certification.Integrated.Cuts.Sequential
theorem Program.control {U : Type}
    {Z : Certification.Integrated.Cuts.Sequential.Register}
    {T : U → Certification.Integrated.Cuts.Sequential.Register}
    (N : Instruments.Readout Z T) {X : Θ → Mat Z.X} {R : N.Event → Ω → Θ → ℝ}
    (hm : ∀ y x, AEStronglyMeasurable (fun i => R i y x) N.events.mass)
    (hn : ∀ i, N.events.good i → Program f Ω ks (fun x => N.transfer (X x) i) (R i)) :
    Program f Ω ks X (Aggregate N.events.mass R) :=
  MeasurablePolicy.Integrates.raw (R:=@Program D Θ _ _ f Ω _ ks) (Program.integrates f ks) N hm hn

/-- A CP instrument on the incoming memory and a single channel slot.
The separate outcome spaces may represent different register widths. -/
structure Raw (D A : Type) [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] where
  I : Type
  countable : Countable I
  space : I → Type
  measurable : ∀ i, MeasurableSpace (space i)
  output : I → Certification.Integrated.Cuts.Sequential.Register
  sector : ∀ i, Sector (space i) (Entry D A) (output i).X
  H : Mat (Entry D A)
  weight : RawReport.Weight sector H
  valid : Admissible H
  good : ∀ i, space i → Prop
  full : ∀ i, ∀ᵐ x ∂(sector i).mass, good i x

attribute [instance] Raw.countable Raw.measurable

namespace Raw
variable (T : Raw D A)

def report := RawReport.lift T.weight T.full

theorem allowed : Allowed T.report := by
  rw [Allowed,report,RawReport.effect_lift]
  exact T.valid

theorem recover (K : Mat (D × D)) (Z : Mat A) (i : T.I) {s : Set (T.space i)}
    (hs : MeasurableSet s) :
    (∫ x in s, T.report.output (fun _ : Unit => K ⊗ₖ Z) ⟨i,x⟩ () ∂(T.sector i).mass) =
      forward (K ⊗ₖ Z) ((T.sector i).op s) :=
  RawReport.recover T.weight T.full _ i hs

theorem stage {Q : T.report.events.X → Ω → Θ → ℝ}
    (hk : ∀ i, Nonempty (T.output i).X ∧ Fintype.card (T.output i).X ≤ k+1)
    (hm : T.report.Measurable Q)
    (h : ∀ i, T.report.events.good i →
      Program f Ω ks (evaluated f X (T.report.map i)) (Q i)) :
    Program f Ω (k::ks) X (T.report.expected Q) :=
  .stage T.allowed (fun i _ => hk i.1) hm h

end Raw

#print axioms Program.control
#print axioms Raw.allowed
#print axioms Raw.recover
#print axioms Raw.stage
end Phase.MemorySchedule.Capacity
