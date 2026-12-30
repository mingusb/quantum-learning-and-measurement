import ResetBridgeRenewAssignments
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

omit [MeasurableSpace Y] in
lemma selected_total (b : ι → Y) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ X : ℕ → Mat A, (∀ i, proc V (X i)) →
      ∑ j, w j * checked depth C X (b j) = 1) :
    Valid V (fun i => depth (b i)) (β := fun i => β (b i)) (fun i => rescale (w i) (C (b i))) := by
  intro X hx
  have he (y : Y) : (checked depth C X y : ℂ) = ((C y).push (tape (depth y) X)).trace := by
    rw [checked,Operation.trace_push]
    exact (trace_real ((C y).pull_psd (PosSemidef.one)).isHermitian
        (Phase.tensor_psd _ (fun i => (hx _).1)).isHermitian)
  have ht := congrArg Complex.ofReal (h X hx)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,he,Complex.ofReal_one] at ht
  simpa only [rescale_push (hw _),trace_smul,Complex.real_smul] using ht

theorem Normalized.selected (h : Normalized V μ depth C) (hd : ∀ y, depth y ≤ m)
    {q : Y → J → ℝ} (hq : ∀ j, Integrable (fun y => q y j) μ) :
    ∃ (k : ℕ) (b : Fin k → Y) (w : Fin k → ℝ),
      (∀ i, 0 ≤ w i) ∧ Valid V (fun i => depth (b i)) (β := fun i => β (b i)) (fun i => rescale (w i) (C (b i))) ∧
      ∀ j, ∑ i, w i * q (b i) j = ∫ y, q y j ∂μ := by
  obtain ⟨ι,_,x,hx,he⟩ := spanning m V
  let g := fun y => Sum.elim (fun i => checked depth C (x i) y) (q y)
  have hg (i) : Integrable (fun y => g y i) μ := by
    cases i with
    | inl i => exact (h _ (hx i)).1
    | inr j => exact hq j
  obtain ⟨k,b,w,hw,_,ht⟩ := Block.Cubature.simultaneous (integrable_const (0:ℝ)) (q := g) hg
  refine ⟨k,b,w,hw,selected_total b w hw ?_,fun j => ht (.inr j)⟩
  let T := ∑ i, w i • checkMap C hd (b i)
  have hr (X) : T (pages m X) = ∑ i, w i * checked depth C X (b i) := by
    simp only [T,LinearMap.sum_apply,LinearMap.smul_apply,checkMap_eq,smul_eq_mul]
  have hg' (i : ι) : T (pages m (x i)) = 1 :=
    (hr _).trans ((ht (.inl i)).trans (h _ (hx i)).2)
  exact fun X hX => (hr _).symm.trans (he T hg' X hX)

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.selected_total
#print axioms QuantumLearning.Reset.Renewal.Normalized.selected
