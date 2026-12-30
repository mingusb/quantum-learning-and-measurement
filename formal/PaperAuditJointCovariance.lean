import PaperAuditJointImplementation

/-!
# A physical lottery preserving the complete derivative matrix
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {ι Ω : Type} {p h r : ℕ} [DecidableEq ι]
    {P : ι → List Port} {slots : Ω → Finset ι}
    {f : (Fin p → ℝ) → ∀ i, Sq (P i) ℂ} {D : ∀ i, (Fin p → ℝ) →L[ℝ] Sq (P i) ℂ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hp : ∀ x i, proc (portSpace (P i)) (f x i))

variable [Fintype Ω] [Nonempty Ω]
    {A : Ω → Type} [∀ w, Fintype (A w)]
    {H : ∀ w, A w → Mat (Row (wiresOf P) (slots w))}
include ha ho hp
theorem covariance (hc : Test slots (spaces P) H)
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    {Y : Fin h → (Σ w, A w) → ℝ} {μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin p) ℝ}
    {V : Matrix (Fin h) (Fin h) ℝ}
    (hy : Joint (transcript slots H f) Y μ G V) (hr : G.rank = r) (hr' : 0 < r) :
    ∃ (R : Type) (_ : Fintype R) (Q : R → (Fin p → ℝ) → ℝ)
        (Z : Fin h → R → ℝ) (W : Matrix (Fin h) (Fin h) ℝ),
      Randomized (Apparatus slots P f) r R Q ∧ StopBridge.Law Q ∧ Joint Q Z μ G W ∧
      W ≤ (9 * (r : ℝ)) • V := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨R,_,Q,Z,W,hd,h'⟩ := vector hc (fun i => portSpace_traceless _) hp hf hy hr hr'
  refine ⟨R,_,Q,Z,W,?_,h'⟩
  cases hd with
  | choose h₀ h => exact Randomized.choose h₀ (fun i => built ha ho hp (h i))

#print axioms covariance
end QuantumLearning.Several
