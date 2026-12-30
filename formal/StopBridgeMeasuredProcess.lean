import StopBridgeMeasuredDurations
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
open QuantumLearning.StopBridge.Dyadic
variable {A : Type} [Fintype A] [DecidableEq A] {V : Submodule ℝ (Mat A)}
  {f : E → Mat A} {F : Set (List ℕ)} {n m : ℕ}
namespace Stop
variable [Fintype ι] {d : ι → ℕ} {M : ∀ i, Report (Fin (d i) → A)}
inductive Program (V : Submodule ℝ (Mat A)) (f : E → Mat A) (Ω : Type) [Fintype Ω] :
    Set (List ℕ) → {α : Type} → [Fintype α] → [DecidableEq α] →
    (E → Mat α) → (Ω → E → ℝ) → Prop
  | measure {α : Type} [Fintype α] [DecidableEq α] {S : Set (List ℕ)}
      (X : E → Mat α) {H : Ω → Mat α} (hl : [] ∈ S) (hh : POVM H) :
      Program V f Ω S X (fun y x => rp (H y) (X x))
  | process {α J : Type} [Fintype α] [DecidableEq α] [MeasurableSpace J]
      {μ : Measure J} [IsFiniteMeasure μ] {good : J → Prop}
      {A : J → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
      {C : ∀ j, Operation α (A j)} {S : Set (List ℕ)} {X : E → Mat α} {G : J → Ω → E → ℝ}
      (hn : Normalized μ C) (hg : ∀ᵐ j ∂μ, good j)
      (hm : ∀ y x, AEStronglyMeasurable (fun j => G j y x) μ)
      (next : ∀ j, good j → Program V f Ω S ((C j).push ∘ X) (G j)) :
      Program V f Ω S X (Aggregate μ G)
  | step {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]
      {d : J → ℕ} {M : ∀ i, Report (Fin (d i) → A)} {F : Set (List ℕ)}
      {X : E → Mat α} {G : ∀ i, (M i).events.X → Ω → E → ℝ}
      (hp : Durations V d M) (hl : ∀ i, (Declared.after F (d i)).Nonempty)
      (hm : ∀ i, (M i).Measurable (G i))
      (next : ∀ i j, (M i).events.good j → Program V f Ω (Declared.after F (d i))
        (fun x => X x ⊗ₖ (M i).output (slots f (d i)) j x) (G i j)) :
      Program V f Ω F X (marginal (fun i => (M i).expected (G i)))

theorem Program.reduce (h : Program V f Ω F X P)
    (hf : ∀ x, proc V (f x)) (hs : F.Finite) (hx : ∀ x, (X x).PosSemidef) :
    Stopped V f Ω F X P := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | @process α J _ _ _ μ _ good B _ _ C F X G hn hg hm _ ih =>
    have hr (j) (hj : good j) := ih j hj hs (fun x => (C j).push_psd (hx x))
    refine select (R:=@Stopped A _ _ E V f Ω _ F)
      (fun hc h => .process hc h) (fun h k _ => scale h k)
      hn hg hm (along_fg (rank f) (coordinates_fg X) hs) ?_ ?_ hr
    · exact fun j hj => response (hr j hj) ((contains X).push (C j))
    · exact fun j hj => distribution (hr j hj) hf (fun x => (C j).push_psd (hx x))
  | @step α J _ _ _ d M F X G hp hl hm _ ih =>
    refine Stop.step hf hs hp hl hm hx fun i j hj => ih i j hj (finite_after hs _) fun x => ?_
    exact (hx x).kronecker (((M i).map j).push_psd (copies_psd _ (hf x).1))

theorem Program.integrates : Integrates (@Program E A _ _ V f Ω _ F) :=
  fun hn hg hm h => .process hn hg hm h

theorem Program.finite (h : Stopped V f Ω F X P) : Program V f Ω F X P := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | process hc _ ih => exact closed integrates hc ih
  | @step α J _ _ _ B _ _ d C F X G hc hl _ ih =>
    have he : Durations V d (fun i => Report.single (C i)) :=
      (valid_iff (d:=d) (M:=fun i => Report.single (C i)) (C:=C)
        (fun i => (Report.single_effect (C i)).symm)).mp hc
    have h := Program.step (X:=X) (f:=f) he hl
      (fun i => Report.single_measurable (C i) (G i)) (fun i _ _ => ih i)
    simpa only [Report.single_expected] using h

#print axioms Program.reduce
#print axioms Program.integrates
#print axioms Program.finite
end Stop
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
