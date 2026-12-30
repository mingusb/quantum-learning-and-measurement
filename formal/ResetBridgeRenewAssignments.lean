import ResetBridgeRenewDistance
import ResetBridgeRecordRawStage
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Dyadic Reuse.Records MeasureTheory

variable {A Ω α ι J : Type} [Fintype A] [DecidableEq A] [Fintype Ω] [Fintype ι]
  [Fintype α] [DecidableEq α] [Fintype J]
  {V : Submodule ℝ (Mat A)} {m : ℕ} {L : Set (List ℕ)}
  {U : Ω → Mat A → Mat α →ₗ[ℝ] ℝ} {P : Ω → Mat A → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {β : Y → Type} [∀ y, Fintype (β y)] [∀ y, DecidableEq (β y)]
  {depth : Y → ℕ} {C : ∀ y, Operation (Fin (depth y) → A) (β y)}

abbrev Pages (m : ℕ) (A : Type) := (i : Fin (m+1)) → Mat (Fin i.val → A)

def pages (m : ℕ) (X : ℕ → Mat A) : Pages m A := fun i => tape i.val X

theorem spanning (m : ℕ) (V : Submodule ℝ (Mat A)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → Mat A), (∀ j i, proc V (x j i)) ∧
      ∀ T : Pages m A →ₗ[ℝ] ℝ, (∀ j, T (pages m (x j)) = 1) →
      ∀ X, (∀ i, proc V (X i)) → T (pages m X) = 1 := by
  classical
  let W : Set (Pages m A × ℝ) :=
    {p | ∃ X : ℕ → Mat A, (∀ i, proc V (X i)) ∧ p = (pages m X,1)}
  obtain ⟨B,hB,he,hl⟩ := exists_linearIndependent ℝ W
  let _ := hl.finite
  choose x hx ha using fun b : B => (show ∃ X : ℕ → Mat A, (∀ i, proc V (X i)) ∧
    b.val = (pages m X,1) from hB b.prop)
  refine ⟨B,Fintype.ofFinite _,x,hx,?_⟩
  intro T hT X hX
  let K : Pages m A × ℝ →ₗ[ℝ] ℝ :=
    T.comp (LinearMap.fst ℝ _ _) - LinearMap.snd ℝ _ _
  have ht : Submodule.span ℝ W ≤ LinearMap.ker K := by
    rw [← he,Submodule.span_le]
    intro b hb
    rw [show b = _ from ha ⟨b,hb⟩]
    exact sub_eq_zero.mpr (hT ⟨b,hb⟩)
  have hp : (pages m X,1) ∈ W := ⟨X,hX,rfl⟩
  exact sub_eq_zero.mp (show T (pages m X) - 1 = 0 from ht (Submodule.subset_span hp))

def checked (depth : Y → ℕ) (C : ∀ y, Operation (Fin (depth y) → A) (β y))
    (X : ℕ → Mat A) (y : Y) := ((C y).push (tape (depth y) X)).trace.re

def Normalized (V : Submodule ℝ (Mat A)) (μ : Measure Y) (depth : Y → ℕ)
    (C : ∀ y, Operation (Fin (depth y) → A) (β y)) :=
  ∀ X : ℕ → Mat A, (∀ i, proc V (X i)) →
    Integrable (checked depth C X) μ ∧ (∫ y, checked depth C X y ∂μ) = 1

omit [DecidableEq A] [MeasurableSpace Y] in
def checkMap (C : ∀ y, Operation (Fin (depth y) → A) (β y)) (hd : ∀ y, depth y ≤ m)
    (y : Y) : Pages m A →ₗ[ℝ] ℝ :=
  (pairMap ((C y).pull 1)).comp (LinearMap.proj (⟨depth y,Nat.lt_succ_of_le (hd y)⟩ : Fin (m+1)))

omit [DecidableEq A] [MeasurableSpace Y] in
lemma checkMap_eq (hd : ∀ y, depth y ≤ m) (X : ℕ → Mat A) (y : Y) :
    checkMap C hd y (pages m X) = checked depth C X y := by
  change rp ((C y).pull 1) (tape (depth y) X) = _
  exact congrArg Complex.re ((C y).trace_push _).symm

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.spanning
#print axioms QuantumLearning.Reset.Renewal.checkMap_eq
