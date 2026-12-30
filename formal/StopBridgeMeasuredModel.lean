import StopBridgeMeasuredPrograms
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
def slots (f : E → Mat A) (n : ℕ) (x : E) := copies n (f x)

def span (f : E → Mat A) (n : ℕ) := coordinates (slots f n)

omit [DecidableEq A] in
theorem rank (f : E → Mat A) (n : ℕ) : (span f n).FG := coordinates_fg _

theorem model (hf : ∀ x, proc V (f x)) : Model (blocks V f) (span f) := by
  refine ⟨rank f,?_⟩
  rintro n β _ _ _ ⟨C,hc,rfl⟩
  refine ⟨fun x => C.push_psd (copies_psd n (hf x).1),?_,(contains (slots f n)).push C⟩
  intro x
  rw [C.trace_push]
  exact hc (fun _ => f x) (fun _ => hf x)

theorem allowed {M : Report (Fin n → A)} (h : Phase.normalized V M.effect) :
    Allowed (blocks V f) n (slots f n) M :=
  fun C he => ⟨C,he.symm ▸ h,rfl⟩

theorem laboratory (hf : ∀ x, proc V (f x)) (hs : F.Finite) :
    Realizable (blocks V f) F P ↔ Laboratory V f F P :=
  realizable_iff (model hf) hs

theorem report {M : Report (Fin n → A)} {G : M.events.X → Ω → E → ℝ}
    (hf : ∀ x, proc V (f x)) (h : Phase.normalized V M.effect)
    (hg : M.Measurable G) (hr : ∀ j, M.events.good j →
      Program (blocks V f) Ω (Declared.after F n)
        (fun x => X x ⊗ₖ M.output (slots f n) j x) (G j)) :
    Program (blocks V f) Ω F X (M.expected G) :=
  .report n (fun x => copies_psd n (hf x).1) (allowed h) hg hr

#print axioms model
#print axioms allowed
#print axioms laboratory
#print axioms report
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
