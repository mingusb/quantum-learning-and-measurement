import PaperAuditJointApparatus

/-!
# The nuisance-robust lottery uses actual instruments and one qubit
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {ι Ω E : Type} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ι → List Port} {slots : Ω → Finset ι}
    {f : E → ∀ i, Sq (P i) ℂ} {D : ∀ i, E →L[ℝ] Sq (P i) ℂ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hp : ∀ x i, proc (portSpace (P i)) (f x i))

include ha ho hp
theorem built {Y : Type} [Fintype Y] {Q : Y → E → ℝ}
    (h : Draw (Prepared slots (spaces P) f D) Y Q) :
    Draw (Apparatus slots P f) Y Q := by
  cases h with
  | mix hc hw hs h => exact Draw.mix hc hw hs (fun i => apparatus ha ho hp (h i))

variable [Fintype Ω] [Nonempty Ω]
    {A : Ω → Type} [∀ w, Fintype (A w)]
    {H : ∀ w, A w → Mat (Row (wiresOf P) (slots w))}

theorem implemented [FiniteDimensional ℝ E] (h : Test slots (spaces P) H)
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    {Y : (Σ w, A w) → ℝ} {g : E →L[ℝ] ℝ}
    (hy : Calibrated (transcript slots H f) Y g) :
    ∃ (R : Type) (_ : Fintype R) (Q : R → E → ℝ) (Z : R → ℝ),
      Draw (Apparatus slots P f) R Q ∧ StopBridge.Law Q ∧
      nominal Q Z = nominal (transcript slots H f) Y ∧ Calibrated Q Z g ∧
      risk Q Z ≤ 9 * risk (transcript slots H f) Y := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨R,_,Q,Z,hd,h'⟩ := scalar h (fun i => portSpace_traceless _) hp hf hy
  exact ⟨_,_,_,_,built ha ho hp hd,h'⟩

#print axioms built
#print axioms implemented
end QuantumLearning.Several
