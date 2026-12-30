import ResetBridgeRecordProgram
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

variable {W : ∀ y, Ω → E → Mat (A y) →ₗ[ℝ] ℝ}

theorem Integrated.select (h : Integrated D μ C W U) (hc : Density μ C)
    (f : J → E) (hf : ∀ j, f j ∈ D) :
    ∃ (k : ℕ) (b : Fin k → Y) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧
      Complete (fun i => rescale (w i) (C (b i))) ∧
      ∀ j ω, collapse (fun i => rescale (w i) (C (b i)))
        (fun i => W (b i)) ω (f j) = U ω (f j) := by
  let G := Module.finBasis ℝ (Mat α)
  let T := Fin (Module.finrank ℝ (Mat α))
  let q := fun y (u : J × Ω × T) => W y u.2.1 (f u.1) ((C y).push (G u.2.2))
  have hq (u : J × Ω × T) : Integrable (fun y => q y u) μ :=
    (h _ _ (hf _) _).1
  obtain ⟨k,b,w,hw,ht,he⟩ := hc.selected (q := q) hq
  refine ⟨k,b,w,hw,ht,fun j ω => G.ext fun i => ?_⟩
  rw [collapse,LinearMap.sum_apply,← (h ω _ (hf j) (G i)).2]
  refine Eq.trans ?_ (he (j,ω,i))
  refine Finset.sum_congr rfl (fun z _ => ?_)
  change W (b z) ω (f j) ((rescale (w z) (C (b z))).push (G i)) = _
  rw [rescale_push (hw z),map_smul]
  rfl

omit [DecidableEq α] [Fintype Ω] [Fintype J] in
lemma collapse_agree {A : ι → Type} (C : ∀ i, Operation α (A i))
    {W T : ∀ i, Ω → E → Mat (A i) →ₗ[ℝ] ℝ} (e : E)
    (h : ∀ i ω, W i ω e = T i ω e) (ω : Ω) :
    collapse C W ω e = collapse C T ω e := by
  unfold collapse
  simp only [h]

theorem integrated_reduce (h : Integrated D μ C W U) (hc : Density μ C)
    (f : J → E) (hf : ∀ j, f j ∈ D)
    (ih : ∀ y, ∃ T, FiniteProgram B S T ∧ ∀ j ω, T ω (f j) = W y ω (f j)) :
    ∃ T, FiniteProgram B S T ∧ ∀ j ω, T ω (f j) = U ω (f j) := by
  obtain ⟨k,b,w,_,ht,he⟩ := h.select hc f hf
  choose T hT hW using fun i => ih (b i)
  refine ⟨_,FiniteProgram.process ht hT,fun j ω => ?_⟩
  exact (collapse_agree _ (f j) (fun i => hW i j) ω).trans (he j ω)

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.Integrated.select
#print axioms QuantumLearning.Reset.Reuse.Records.integrated_reduce
