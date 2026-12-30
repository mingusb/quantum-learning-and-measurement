import ResetBridgeRenewSelected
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

def combine {β : ι → Type} [∀ i, Fintype (β i)] (depth : ι → ℕ)
    (C : ∀ i, Operation (Fin (depth i) → A) (β i))
    (W : ∀ i, Ω → Mat A → Mat (α × β i) →ₗ[ℝ] ℝ) (ω : Ω) (X : Mat A) :=
  ∑ i, (W i ω X).comp (Reuse.Records.attach (output depth C id i X))

def Supply (V : Submodule ℝ (Mat A)) (μ : Measure Y) (depth : Y → ℕ)
    (C : ∀ y, Operation (Fin (depth y) → A) (β y))
    (W : ∀ y, Ω → Mat A → Mat (α × β y) →ₗ[ℝ] ℝ)
    (U : Ω → Mat A → Mat α →ₗ[ℝ] ℝ) : Prop :=
  ∀ ω X, proc V X → ∀ Z,
    Integrable (fun y => W y ω X (Z ⊗ₖ output depth C id y X)) μ ∧
      (∫ y, W y ω X (Z ⊗ₖ output depth C id y X) ∂μ) = U ω X Z

variable {W : ∀ y, Ω → Mat A → Mat (α × β y) →ₗ[ℝ] ℝ}

omit [DecidableEq α] in
theorem Supply.select (h : Supply V μ depth C W U) (hc : Normalized V μ depth C)
    (hd : ∀ y, depth y ≤ m) (f : J → Mat A) (hf : ∀ j, proc V (f j)) :
    ∃ (k : ℕ) (b : Fin k → Y) (w : Fin k → ℝ),
      Valid V (fun i => depth (b i)) (β := fun i => β (b i)) (fun i => rescale (w i) (C (b i))) ∧
      ∀ j ω, combine (β := fun i => β (b i)) (fun i => depth (b i))
        (fun i => rescale (w i) (C (b i))) (fun i => W (b i)) ω (f j) = U ω (f j) := by
  let G := Module.finBasis ℝ (Mat α)
  let T := Fin (Module.finrank ℝ (Mat α))
  let q := fun y (u : J × Ω × T) =>
    W y u.2.1 (f u.1) (G u.2.2 ⊗ₖ output depth C id y (f u.1))
  have hq (u : J × Ω × T) : Integrable (fun y => q y u) μ := (h _ _ (hf _) _).1
  obtain ⟨k,b,w,hw,ht,he⟩ := hc.selected hd (q := q) hq
  refine ⟨k,b,w,ht,fun j ω => G.ext fun i => ?_⟩
  rw [combine,LinearMap.sum_apply,← (h ω _ (hf j) (G i)).2]
  refine Eq.trans ?_ (he (j,ω,i))
  refine Finset.sum_congr rfl fun z _ => ?_
  change W (b z) ω (f j) (G i ⊗ₖ (rescale (w z) (C (b z))).push (copies _ (f j))) = _
  rw [rescale_push (hw z),Matrix.kronecker_smul,map_smul]
  rfl

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.Supply.select
