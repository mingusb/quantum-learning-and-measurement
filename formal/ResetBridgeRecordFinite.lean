import ResetBridgeRecordRescale
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}

def attach (Y : Mat β) : Mat α →ₗ[ℝ] Mat (α × β) where
  toFun X := X ⊗ₖ Y
  map_add' X Z := Matrix.add_kronecker X Z Y
  map_smul' c X := Matrix.smul_kronecker c X Y

def FiniteProgram (B : Declared.Blocks I E) (S : Set (List I))
    (U : Ω → E → Mat α →ₗ[ℝ] ℝ) : Prop :=
  ∀ X : E → Mat α, Declared.Protocol B Ω S X (fun i e => U i e (X e))

theorem measurement (B : Declared.Blocks I E) (hs : [] ∈ S) {H : Ω → Mat α} (hh : POVM H) :
    FiniteProgram B S (fun i _ => pairMap (H i)) :=
  fun X => .measure X hs hh

theorem FiniteProgram.step {i : I} {R : E → Mat β} (hr : B i β R)
    {W : Ω → E → Mat (α × β) →ₗ[ℝ] ℝ} (h : FiniteProgram B (Declared.after S i) W) :
    FiniteProgram B S (fun y e => (W y e).comp (attach (R e))) :=
  fun X => .step i hr (h (fun e => X e ⊗ₖ R e))

def collapse {A : ι → Type} (C : ∀ i, Operation α (A i))
    (W : ∀ i, Ω → E → Mat (A i) →ₗ[ℝ] ℝ) (ω : Ω) (e : E) :=
  ∑ i, (W i ω e).comp (C i).map

theorem FiniteProgram.process {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {C : ∀ i, Operation α (A i)} {W : ∀ i, Ω → E → Mat (A i) →ₗ[ℝ] ℝ}
    (hc : Complete C) (h : ∀ i, FiniteProgram B S (W i)) :
    FiniteProgram B S (collapse C W) := by
  intro X
  have he := Declared.Protocol.process (S := S) (X := X)
    (P := fun i y e => W i y e ((C i).push (X e))) hc
    (fun i => h i ((C i).push ∘ X))
  simpa only [collapse,LinearMap.sum_apply,LinearMap.comp_apply,marginal] using! he

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.measurement
#print axioms QuantumLearning.Reset.Reuse.Records.FiniteProgram.step
#print axioms QuantumLearning.Reset.Reuse.Records.FiniteProgram.process
