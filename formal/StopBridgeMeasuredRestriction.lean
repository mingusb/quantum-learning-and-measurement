import StopBridgeMeasuredInterpolation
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
theorem restrict (h : Declared.Protocol (blocks V id) Ω F U Z) (f : E → Mat A) :
    Declared.Protocol (blocks V f) Ω F (U ∘ f) (fun y => Z y ∘ f) := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | process hc _ ih => exact .process hc ih
  | step n hy _ ih =>
    obtain ⟨C,ht,rfl⟩ := hy
    exact .step n ⟨C,ht,rfl⟩ ih

theorem extend (h : Declared.Protocol (blocks V f) Ω F X P)
    (hu : ∀ x, U (f x) = X x) :
    ∃ Z, Declared.Protocol (blocks V id) Ω F U Z ∧ ∀ y x, Z y (f x) = P y x := by
  induction h with
  | @measure α _ _ F X H hl hh =>
    exact ⟨_,.measure U hl hh,fun y x => congrArg (rp (H y)) (hu x)⟩
  | @process α J _ _ _ B _ _ C F X G hc _ ih =>
    choose Z hz he using fun j => ih j (U:=(C j).push ∘ U) (fun x => congrArg (C j).push (hu x))
    exact ⟨_,.process hc hz,fun y x => sum_congr rfl fun j _ => he j y x⟩
  | @step α β _ _ _ _ F X Y P n hy _ ih =>
    obtain ⟨C,hc,rfl⟩ := hy
    obtain ⟨Z,hz,he⟩ := ih (U:=fun e => U e ⊗ₖ C.push (copies n e)) (fun x => by rw [hu])
    exact ⟨_,.step n ⟨C,hc,rfl⟩ hz,he⟩

theorem declared_iff :
    Laboratory V f F P ↔ ∃ Z, Laboratory V id F Z ∧ ∀ y x, Z y (f x) = P y x := by
  constructor
  · rintro ⟨α,_,_,ρ,hρ,ht,h⟩
    obtain ⟨Z,hz,he⟩ := extend h (U:=fun _ => ρ) (fun _ => rfl)
    exact ⟨Z,⟨α,_,_,ρ,hρ,ht,hz⟩,he⟩
  · rintro ⟨Z,⟨α,_,_,ρ,hρ,ht,h⟩,he⟩
    rw [← show (fun y => Z y ∘ f) = P from funext fun y => funext (he y)]
    exact ⟨α,_,_,ρ,hρ,ht,restrict h f⟩

#print axioms restrict
#print axioms extend
#print axioms declared_iff
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
