import StopBridgeMeasuredExtension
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

variable {U : Mat A → Mat α} {Z : Ω → Mat A → ℝ}
namespace Stop
def FullDeclared (V : Submodule ℝ (Mat A)) (f : E → Mat A) (F : Set (List ℕ))
    (P : Ω → E → ℝ) :=
  ∃ Z, Reset.Reuse.Records.Future V F Z ∧ ∀ y x, Z y (f x) = P y x

def FullStopped (V : Submodule ℝ (Mat A)) (f : E → Mat A) (F : Set (List ℕ))
    (P : Ω → E → ℝ) :=
  ∃ Z, Reset.Renewal.Broad V F Z ∧ ∀ y x, Z y (f x) = P y x

theorem full_declared_iff (hf : ∀ x, proc V (f x)) (hs : F.Finite) :
    FullDeclared V f F P ↔ Laboratory V f F P := by
  constructor
  · rintro ⟨Z,hZ,he⟩
    refine Schedules.interpolate (model hf) hs ?_
    intro J _ u
    obtain ⟨Q,hQ,hq⟩ := Reset.Reuse.Records.Archive.reduce hZ (f ∘ u) (fun j => hf (u j))
    exact ⟨fun y => Q y ∘ f,declared_iff.mpr ⟨Q,hQ,fun _ _ => rfl⟩,
      fun j y => (hq j y).trans (he y _)⟩
  · intro h
    obtain ⟨Z,hZ,he⟩ := declared_iff.mp h
    exact ⟨Z,from_finite hZ _,he⟩

theorem full_stopped_iff (hf : ∀ x, proc V (f x)) (hs : Reset.Schedules m F) :
    FullStopped V f F P ↔ Feasible V f F P := by
  constructor
  · rintro ⟨Z,hZ,he⟩
    obtain ⟨Q,hQ,hq⟩ := hZ.finite hs
    exact feasible_iff.mpr ⟨Q,hQ,fun y x => (hq y _ (hf x)).trans (he y x)⟩
  · intro h
    obtain ⟨Z,hZ,he⟩ := feasible_iff.mp h
    exact ⟨Z,hZ.include,he⟩

theorem declared_classes (hf : ∀ x, proc V (f x)) (hs : F.Finite) :
    FullDeclared V f F P ↔ Schedules.Realizable (blocks V f) F P :=
  (full_declared_iff hf hs).trans (laboratory hf hs).symm

theorem stopped_classes (hf : ∀ x, proc V (f x)) (hs : Reset.Schedules m F) :
    FullStopped V f F P ↔ Realizable V f F P :=
  (full_stopped_iff hf hs).trans (realizable_iff hf hs.finite).symm

#print axioms full_declared_iff
#print axioms full_stopped_iff
#print axioms declared_classes
#print axioms stopped_classes
end Stop
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
