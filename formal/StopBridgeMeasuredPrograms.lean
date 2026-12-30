import StopBridgeMeasuredProgram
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
omit [Fintype Ω] in
theorem closed {R : Family Ω E} (hr : Integrates R) : Closed R := by
  intro α J _ _ _ A _ _ C X G hc h
  let _ : MeasurableSpace J := ⊤
  let _ : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  rw [marginal_count]
  exact hr (count_branch hc) (good:=fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
    (fun _ _ => Integrable.of_finite.aestronglyMeasurable) (fun j _ => h j)

theorem Program.finite (h : Declared.Protocol B Ω S X P) : Program B Ω S X P := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | process hc _ ih => exact closed integrates hc ih
  | step i hy _ ih => exact .step i hy ih

def Realizable (B : Declared.Blocks I E) (S : Set (List I)) (P : Ω → E → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Program B Ω S (fun _ => X) P

theorem realizable_iff (hB : Model B Q) (hs : S.Finite) :
    Realizable B S P ↔ Declared.Physical B S P := by
  constructor
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,h.reduce hB hs fun _ => hx⟩
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,Program.finite h⟩

theorem realizable_eq (hB : Model B Q) (hs : S.Finite) :
    (fun Ω _ => Realizable (Ω:=Ω) B S : Procedures E) = (fun Ω _ => Declared.Physical (Ω:=Ω) B S : Procedures E) := by
  funext Ω inst P
  exact propext (realizable_iff hB hs)

#print axioms closed
#print axioms Program.finite
#print axioms realizable_eq
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
