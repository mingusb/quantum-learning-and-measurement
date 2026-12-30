import StopBridgeControlsRealization
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
variable {Q : Event → ℝ → ℝ}
open Phase.Certification.Integrated.Cuts
open Phase.Certification.Integrated.Cuts.Sequential
theorem readout_integrates (flex : Bool) (B : Multiset ℕ) :
    MeasurablePolicy.Integrates (@Readout flex B) :=
  fun hn hg hm h => .process hn hg hm h

theorem boundary {D : Register} {A : ι → Register}
    (N : Instruments.Readout D A) {Z : ℝ → Mat D.X} {R : N.Event → Event → ℝ → ℝ}
    (hm : ∀ y x, AEStronglyMeasurable (fun i => R i y x) N.events.mass)
    (hn : ∀ i, N.events.good i → Readout flex B (fun x => N.transfer (Z x) i) (R i)) :
    Readout flex B Z (Aggregate N.events.mass R) :=
  MeasurablePolicy.Integrates.raw (R:=@Readout flex B) (readout_integrates flex B) N hm hn

/-- A CP-map-valued measure in each sector. Output dimensions may be
unbounded, with finite dimension at each outcome. -/
structure Instrument (α : Type) [Fintype α] [DecidableEq α] where
  I : Type
  countable : Countable I
  space : I → Type
  measurable : ∀ i, MeasurableSpace (space i)
  output : I → Register
  sector : ∀ i, Sector (space i) α (output i).X
  H : Mat α
  weight : RawReport.Weight sector H
  good : ∀ i, space i → Prop
  full : ∀ i, ∀ᵐ x ∂(sector i).mass, good i x

attribute [instance] Instrument.countable Instrument.measurable

namespace Instrument
variable (M : Instrument α)

def report : Report α := RawReport.lift M.weight M.full

theorem effect : M.report.effect = M.H := RawReport.effect_lift M.weight M.full

theorem recover (Z : Mat α) (i : M.I) {s : Set (M.space i)} (hs : MeasurableSet s) :
    (∫ x in s, M.report.output (fun _ : Unit => Z) ⟨i,x⟩ () ∂(M.sector i).mass) =
      QuantumLearning.Reset.Reuse.Records.forward Z ((M.sector i).op s) :=
  RawReport.recover M.weight M.full Z i hs

end Instrument

#print axioms boundary
#print axioms Instrument.effect
#print axioms Instrument.recover
end Controls
end QuantumLearning.StopBridge.Circle
