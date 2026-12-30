import StopBridgeMeasuredSupply
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
inductive Program (B : Declared.Blocks I E) (Ω : Type) [Fintype Ω] :
    Set (List I) → {α : Type} → [Fintype α] → [DecidableEq α] →
    (E → Mat α) → (Ω → E → ℝ) → Prop
  | measure {α : Type} [Fintype α] [DecidableEq α] {S : Set (List I)}
      (X : E → Mat α) {H : Ω → Mat α} (hl : [] ∈ S) (hh : POVM H) :
      Program B Ω S X (fun y x => rp (H y) (X x))
  | process {α J : Type} [Fintype α] [DecidableEq α] [MeasurableSpace J]
      {μ : Measure J} [IsFiniteMeasure μ] {good : J → Prop}
      {A : J → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
      {C : ∀ j, Operation α (A j)} {S : Set (List I)} {X : E → Mat α} {G : J → Ω → E → ℝ}
      (hn : Normalized μ C) (hg : ∀ᵐ j ∂μ, good j)
      (hm : ∀ y x, AEStronglyMeasurable (fun j => G j y x) μ)
      (next : ∀ j, good j → Program B Ω S ((C j).push ∘ X) (G j)) :
      Program B Ω S X (Aggregate μ G)
  | step {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {S : Set (List I)} {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ}
      (i : I) (hy : B i β Y)
      (next : Program B Ω (Declared.after S i) (fun x => X x ⊗ₖ Y x) P) :
      Program B Ω S X P
  | report {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {S : Set (List I)} {X : E → Mat α} {Y : E → Mat β}
      {M : Report β} {G : M.events.X → Ω → E → ℝ}
      (i : I) (hy : ∀ x, (Y x).PosSemidef)
      (ha : Allowed B i Y M) (hg : M.Measurable G)
      (next : ∀ j, M.events.good j → Program B Ω (Declared.after S i)
        (fun x => X x ⊗ₖ M.output Y j x) (G j)) :
      Program B Ω S X (M.expected G)

theorem Program.reduce (h : Program B Ω S X P)
    (hB : Model B Q) (hs : S.Finite) (hx : ∀ x, (X x).PosSemidef) :
    Declared.Protocol B Ω S X P := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | @process α J _ _ _ μ _ good A _ _ C S X G hn hg hm _ ih =>
    have hr (j) (hj : good j) := ih j hj hs (fun x => (C j).push_psd (hx x))
    refine select (R := @Declared.Protocol E I B Ω _ S)
      (fun hc h => .process hc h) (fun h k _ => scale h k)
      hn hg hm (along_fg hB.rank (coordinates_fg X) hs) ?_ ?_ hr
    · exact fun j hj => response (hr j hj) hB ((contains X).push (C j))
    · exact fun j hj => distribution (hr j hj) hB (fun x => (C j).push_psd (hx x))
  | step i hy _ ih =>
    exact .step i hy (ih (finite_after hs i) fun x => (hx x).kronecker ((hB.valid i hy).1 x))
  | @report α β _ _ _ _ S X Y M G i hy ha hg _ ih =>
    refine supply hB hs hx hy ha hg fun j hj => ih j hj (finite_after hs i) fun x => ?_
    exact (hx x).kronecker ((M.map j).push_psd (hy x))

theorem Program.integrates : Integrates (@Program E I B Ω _ S) :=
  fun hn hg hm h => .process hn hg hm h

#print axioms Program.reduce
#print axioms Program.integrates
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
