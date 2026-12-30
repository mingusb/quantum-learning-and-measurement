import PaperAuditSeveralMatrix

/-!
# Preserving every identifiable direction with one qubit and classical randomization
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
    {A : Ω → Type} [∀ w, Fintype (A w)]
    {H : ∀ w, A w → Mat (Row (wiresOf P) (slots w))}

include ha ho hp

theorem retain (hc : Test slots (spaces P) H)
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    (hr : (matrix (experiment hc hp hf)).rank = r) (hr' : 0 < r) :
    ∃ (B : Type) (_ : Fintype B) (Q : StopBridge.Reference (Params p) B),
      Randomized (Apparatus slots P f) r B Q.Q ∧
        matrix (experiment hc hp hf) ≤ (9 * (r:ℝ)) • matrix Q := by
  let R := experiment hc hp hf
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨B,_,L,Z,W,hrand,hq,hj,hw⟩ :=
    vector hc (fun i => portSpace_traceless _) hp hf (score_joint R) hr hr'
  obtain ⟨Q,hQ⟩ := represented (whole hf hrand) hq
  refine ⟨B,_,Q,?_,matrix_bound R Q (by positivity) ?_⟩
  · rw [hQ]
    cases hrand with
    | choose h₀ h => exact Randomized.choose h₀ (fun i => built ha ho hp (h i))
  · rw [hQ]
    exact compare R hq hj (by positivity) hw

#print axioms retain
end QuantumLearning.Several.Fisher
