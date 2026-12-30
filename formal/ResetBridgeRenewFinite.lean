import ResetBridgeRenewSupply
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

def Implemented (V : Submodule ℝ (Mat A)) (L : Set (List ℕ))
    (U : Ω → Mat A → Mat α →ₗ[ℝ] ℝ) : Prop :=
  ∀ X : Mat A → Mat α, Stopped V id Ω L X (fun i e => U i e (X e))

theorem Implemented.process {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    {C : ∀ i, Operation α (B i)} {W : ∀ i, Ω → Mat A → Mat (B i) →ₗ[ℝ] ℝ}
    (hc : Complete C) (h : ∀ i, Implemented V L (W i)) :
    Implemented V L (collapse C W) := by
  intro X
  have he := Stopped.process (F := L) (X := X)
    (P := fun i y e => W i y e ((C i).push (X e))) hc
    (fun i => h i ((C i).push ∘ X))
  simpa only [collapse,LinearMap.sum_apply,LinearMap.comp_apply,marginal] using! he

variable {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {d : ι → ℕ} {K : ∀ i, Operation (Fin (d i) → A) (B i)}
  {W T : ∀ i, Ω → Mat A → Mat (α × B i) →ₗ[ℝ] ℝ}

theorem Implemented.offer (hc : Valid V d K) (hl : ∀ i, (Declared.after L (d i)).Nonempty)
    (h : ∀ i, Implemented V (Declared.after L (d i)) (W i)) :
    Implemented V L (combine d K W) := by
  intro X
  have he := Stopped.step (F := L) (X := X)
    (P := fun i y e => W i y e (X e ⊗ₖ output d K id i e)) hc hl
    (fun i => h i (fun e => X e ⊗ₖ output d K id i e))
  simpa only [combine,LinearMap.sum_apply,LinearMap.comp_apply,marginal] using! he

omit [Fintype α] [DecidableEq α] [DecidableEq A] [Fintype Ω] [∀ i, DecidableEq (B i)] in
lemma combine_agree (X : Mat A) (h : ∀ i ω, W i ω X = T i ω X) (ω : Ω) :
    combine d K W ω X = combine d K T ω X := by
  unfold combine
  simp only [h]

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.Implemented.process
#print axioms QuantumLearning.Reset.Renewal.Implemented.offer
#print axioms QuantumLearning.Reset.Renewal.combine_agree
