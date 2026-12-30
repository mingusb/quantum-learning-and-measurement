import PaperAuditSeveralPlan

/-!
# Same fixed lottery competes with a different optimal tester in each direction
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports


variable {ι Ω : Type} {p r : ℕ} [DecidableEq ι]
    {P : ι → List Port} {slots : Ω → Finset ι}
    {f : (Fin p → ℝ) → ∀ i, Sq (P i) ℂ} {D : ∀ i, (Fin p → ℝ) →L[ℝ] Sq (P i) ℂ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hp : ∀ x i, proc (portSpace (P i)) (f x i))

variable [Fintype Ω] [Nonempty Ω]

include ha ho hp

omit [Fintype Ω] [Nonempty Ω] in
lemma implement {B : Type} [Fintype B] {Q : B → Params p → ℝ} {k : ℕ}
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    (h : Policy (Prepared slots (spaces P) f D) k B Q) :
    LinearResponse Q ∧ Policy (Apparatus slots P f) k B Q := by
  rcases h with h|⟨d,hd,he,h⟩
  · exact ⟨design hf h,Or.inl (apparatus ha ho hp h)⟩
  refine ⟨whole hf h,Or.inr ⟨d,hd,he,?_⟩⟩
  cases h with
  | choose h₀ h => exact Randomized.choose h₀ (fun i => built ha ho hp (h i))

/-- The order of the quantifiers is the point. The lottery is fixed before any
competitor is specified. It works for every benchmark at the same operating point. -/
theorem universal (slots : Ω → Finset ι)
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) :
    ∃ (B : Type) (_ : Fintype B) (Q : StopBridge.Reference (Params p) B),
      Policy (Apparatus slots P f) (1000 * p) B Q.Q ∧
      ∀ (A : Ω → Type) [∀ w, Fintype (A w)]
        (H : ∀ w, A w → Mat (Row (wiresOf P) (slots w))) (hc : Test slots (spaces P) H),
        matrix (experiment hc hp hf) ≤ (9 * (p:ℝ)) • matrix Q := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  have hs := Several.support (S := spaces P) slots (fun i => portSpace_traceless _) hp hf
  obtain ⟨B,_,L,h,hq,hm⟩ := plan (fun v =>
    benchmark_nonneg slots (spaces P) (f 0) (fun i => D i v)) hs
  obtain ⟨hl,hw⟩ := implement ha ho hp hf h
  obtain ⟨Q,hQ⟩ := represented hl hq
  refine ⟨B,_,Q,hQ.symm ▸ hw,?_⟩
  intro A _ H hc
  refine matrix_bound _ _ (by positivity) ?_
  intro v
  obtain ⟨g,hg,he⟩ := touches (experiment hc hp hf)
    (F := envelope slots (spaces P) f D) (bounded hc (fun i => portSpace_traceless _) hp hf) v
  rw [he,hQ]
  exact hm g hg v

#print axioms implement
#print axioms universal
end QuantumLearning.Several.Fisher
