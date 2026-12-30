import StopBridgeCapacitySample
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
variable {W : Submodule ℝ (Θ → ℝ)}
variable {M : Report (Entry D A)} {Q : M.events.X → Ω → Θ → ℝ}
inductive Program (f : Θ → Mat D) (Ω : Type) [Fintype Ω] :
    List ℕ → {A : Type} → [Fintype A] → [DecidableEq A] →
      (Θ → Mat A) → (Ω → Θ → ℝ) → Prop
  | last {A : Type} [Fintype A] [DecidableEq A] {X : Θ → Mat A}
      {C : Ω → Operation (Entry D A) Unit} (hc : Capacity.Normalized C) :
      Program f Ω [] X (finalLaw f X C)
  | process {A I : Type} [Fintype A] [DecidableEq A] [MeasurableSpace I]
      {μ : Measure I} [IsFiniteMeasure μ] {good : I → Prop}
      {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
      {N : ∀ i, Operation A (B i)} {ks : List ℕ} {X : Θ → Mat A} {R : I → Ω → Θ → ℝ}
      (hn : MeasurablePolicy.Normalized μ N) (hg : ∀ᵐ i ∂μ, good i)
      (hm : ∀ y x, AEStronglyMeasurable (fun i => R i y x) μ)
      (next : ∀ i, good i → Program f Ω ks ((N i).push ∘ X) (R i)) :
      Program f Ω ks X (Aggregate μ R)
  | stage {A : Type} [Fintype A] [DecidableEq A] {k : ℕ} {ks : List ℕ} {X : Θ → Mat A}
      {M : Report (Entry D A)} {Q : M.events.X → Ω → Θ → ℝ}
      (ha : Allowed M) (hk : Width M k) (hm : M.Measurable Q)
      (next : ∀ i, M.events.good i → Program f Ω ks (evaluated f X (M.map i)) (Q i)) :
      Program f Ω (k::ks) X (M.expected Q)

theorem Program.reduce (h : Program f Ω ks X P)
    (hu : ∀ θ, (f θ)ᴴ * f θ = 1) (hx : ∀ θ, (X θ).PosSemidef) :
    Plan f Ω ks X P := by
  induction h with
  | last hc => exact .last hc
  | @process A I _ _ _ μ _ good B _ _ N ks X R hn hg hm _ ih =>
    have hr (i) (hi : good i) := ih i hi (fun x => (N i).push_psd (hx x))
    refine MeasurablePolicy.select (R:=@Plan D Θ _ _ f Ω _ ks)
      (closed f ks) (scalable f ks) hn hg hm
      (family_fg f ks (coordinates_fg X)) ?_ ?_ hr
    · exact fun i hi => (hr i hi).contains ((contains X).push (N i))
    exact fun i hi => (hr i hi).distribution hu (fun x => (N i).push_psd (hx x))
  | stage ha hk hm _ ih => exact sample hu hx hm ha hk fun i hi => ih i hi (evaluated_psd _ hx)

theorem Program.integrates (f : Θ → Mat D) (ks : List ℕ) :
    MeasurablePolicy.Integrates (@Program D Θ _ _ f Ω _ ks) :=
  fun hn hg hm h => .process hn hg hm h

#print axioms Program.reduce
#print axioms Program.integrates
end Phase.MemorySchedule.Capacity
