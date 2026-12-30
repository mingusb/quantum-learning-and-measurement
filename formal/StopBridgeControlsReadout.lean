import StopBridgeControlsMeter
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
inductive Readout (flex : Bool) :
    Multiset ℕ → {α : Type} → [Fintype α] → [DecidableEq α] →
    (ℝ → Mat α) → (Event → ℝ → ℝ) → Prop
  | finish {α : Type} [Fintype α] [DecidableEq α] (X : ℝ → Mat α) (H : Meter α) : Readout flex 0 X (H.read X)
  | process {α I : Type} [Fintype α] [DecidableEq α] [MeasurableSpace I]
      {μ : Measure I} [IsFiniteMeasure μ] {good : I → Prop}
      {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
      {C : ∀ i, Operation α (A i)} {B : Multiset ℕ} {X : ℝ → Mat α} {Q : I → Event → ℝ → ℝ}
      (hn : Normalized μ C) (hg : ∀ᵐ i ∂μ, good i)
      (hm : ∀ y x, AEStronglyMeasurable (fun i => Q i y x) μ)
      (next : ∀ i, good i → Readout flex B ((C i).push ∘ X) (Q i)) :
      Readout flex B X (Aggregate μ Q)
  | step {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} {G : Grid n}
      {B : Multiset ℕ} {X : ℝ → Mat α} {M : ∀ i, Report (Circle.entry G i)}
      {Q : ∀ i, (M i).events.X → Event → ℝ → ℝ}
      (hn : 0 < n) (a : ℝ) (ha : Allowed flex B G) (hp : OnGrid G M)
      (hm : ∀ i, (M i).Measurable (Q i))
      (next : ∀ i j, (M i).events.good j →
        Readout flex (B.erase (duration G i))
          (fun x => X x ⊗ₖ (M i).output (slots G a i) j x) (Q i j)) :
      Readout flex B X (marginal (fun i => (M i).expected (Q i)))


theorem project (h : Readout flex B X Q) (q : Bins Ω) :
    Strategy flex Ω B X (fun y => Q (cell q y)) := by
  induction h with
  | finish X H => exact .finish _ (H.bins q)
  | @process α I _ _ _ ν _ good A _ _ C B X Q hn hg hm _ ih =>
    exact .process (Q:=fun i y => Q i (cell q y)) hn hg
      (fun y => hm (cell q y)) ih
  | @step α _ _ n G B X M Q hn a ha hp hm _ ih =>
    exact .step (Q:=fun i j y => Q i j (cell q y)) hn a ha hp
      (fun i y => hm i (cell q y)) ih

theorem binned (h : Readout flex B X Q) (hx : ∀ x, (X x).PosSemidef) (q : Bins Ω) :
    MeasurablePolicy.Distribution X (fun y => Q (cell q y)) :=
  distribution (reduction (project h q) hx) hx

theorem total (h : Readout flex B X Q) (hx : ∀ x, (X x).PosSemidef) (x : ℝ) :
    Q ⟨Set.univ,MeasurableSet.univ⟩ x = (X x).trace.re := by
  let q : Bins Unit := ⟨fun _ => (),fun _ => by simp⟩
  have he : cell q default = ⟨Set.univ,MeasurableSet.univ⟩ := by ext; simp [cell,q]
  simpa only [Fintype.sum_unique,he] using (binned h hx q).total x

#print axioms project
#print axioms binned
#print axioms total
end Controls
end QuantumLearning.StopBridge.Circle
