import ResetBridgeRenewFinite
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

inductive Program (V : Submodule ℝ (Mat A)) (Ω : Type) [Fintype Ω] :
    Set (List ℕ) → {α : Type} → [Fintype α] → [DecidableEq α] →
      (Ω → Mat A → Mat α →ₗ[ℝ] ℝ) → Prop
  | read {α : Type} [Fintype α] [DecidableEq α] {L : Set (List ℕ)}
      {H : Ω → Mat α} (hs : [] ∈ L) (hh : POVM H) :
      Program V Ω L (fun i _ => pairMap (H i))
  | split {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
      {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
      {L : Set (List ℕ)} {C : ∀ i, Operation α (B i)}
      {W : ∀ i, Ω → Mat A → Mat (B i) →ₗ[ℝ] ℝ}
      (hc : Complete C) (h : ∀ i, Program V Ω L (W i)) :
      Program V Ω L (collapse C W)
  | offer {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
      {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
      {L : Set (List ℕ)} {d : ι → ℕ} {C : ∀ i, Operation (Fin (d i) → A) (B i)}
      {W : ∀ i, Ω → Mat A → Mat (α × B i) →ₗ[ℝ] ℝ}
      (hc : Valid V d C) (hl : ∀ i, (Declared.after L (d i)).Nonempty)
      (h : ∀ i, Program V Ω (Declared.after L (d i)) (W i)) :
      Program V Ω L (combine d C W)
  | record {α Y : Type} [Fintype α] [DecidableEq α] [MeasurableSpace Y]
      {μ : Measure Y} [IsProbabilityMeasure μ] {B : Y → Type}
      [∀ y, Fintype (B y)] [∀ y, DecidableEq (B y)]
      {L : Set (List ℕ)} {C : ∀ y, Operation α (B y)}
      {W : ∀ y, Ω → Mat A → Mat (B y) →ₗ[ℝ] ℝ} {U : Ω → Mat A → Mat α →ₗ[ℝ] ℝ}
      (hc : Density μ C) (hw : Integrated {X | proc V X} μ C W U)
      (h : ∀ y, Program V Ω L (W y)) : Program V Ω L U
  | duration {α Y : Type} [Fintype α] [DecidableEq α] [MeasurableSpace Y]
      {μ : Measure Y} [IsProbabilityMeasure μ] {B : Y → Type}
      [∀ y, Fintype (B y)] [∀ y, DecidableEq (B y)]
      {L : Set (List ℕ)} {d : Y → ℕ} {C : ∀ y, Operation (Fin (d y) → A) (B y)}
      {W : ∀ y, Ω → Mat A → Mat (α × B y) →ₗ[ℝ] ℝ} {U : Ω → Mat A → Mat α →ₗ[ℝ] ℝ}
      (hc : Normalized V μ d C) (hl : ∀ y, (Declared.after L (d y)).Nonempty)
      (hw : Supply V μ d C W U)
      (h : ∀ y, Program V Ω (Declared.after L (d y)) (W y)) : Program V Ω L U

theorem program_of_stopped {X : Mat A → Mat α} (h : Stopped V id Ω L X P) :
    ∃ W, Program V Ω L W ∧ ∀ i e, W i e (X e) = P i e := by
  induction h with
  | measure _ hs hh => exact ⟨_,.read hs hh,fun _ _ => rfl⟩
  | process hc _ ih =>
    choose W hw he using ih
    refine ⟨_,.split hc hw,fun i e => ?_⟩
    rw [collapse,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => he j i e
  | step hc hl _ ih =>
    choose W hw he using ih
    refine ⟨_,.offer hc hl hw,fun i e => ?_⟩
    rw [combine,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => he j i e

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.program_of_stopped
