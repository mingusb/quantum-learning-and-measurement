import PaperAuditSeveralForm

/-!
# The simultaneous Fisher guarantee for independent finite quantum processes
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

def experiment (hc : Test slots (spaces P) H) (hp : ∀ x i, proc (portSpace (P i)) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) :
    StopBridge.Reference (Params p) (Σ w, A w) where
  Q := transcript slots H f
  law := regular hc hp hf
  D := fun j => response (onWord (slots j.1) (f 0)) (onWord (slots j.1) D) (H j.1 j.2)
  slope := by
    intro j v
    exact differentiated (f := fun x => onWord (slots j.1) (f x)) (D := onWord (slots j.1) D)
      (fun u i => hf u i) (H j.1) j.2 v

include ha ho hp
/-- The random choice is made once. After taking the entire record,
the same output law Q meets the requirement along every direction. -/
theorem every_direction (hc : Test slots (spaces P) H)
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    (hr : (matrix (experiment hc hp hf)).rank = r) (hr' : 0 < r) :
    ∃ (B : Type) (_ : Fintype B) (Q : B → (Fin p → ℝ) → ℝ),
      Randomized (Apparatus slots P f) r B Q ∧ StopBridge.Law Q ∧
      ∀ v, StopFilter.information (observe v (transcript slots H f)) ≤
        (9 * (r:ℝ)) * StopFilter.information (observe v Q) := by
  let R := experiment hc hp hf
  obtain ⟨B,_,Q,Z,W,hrand,hq,hj,hw⟩ :=
    covariance ha ho hp hc hf (score_joint R) hr hr'
  exact ⟨B,_,Q,hrand,hq,compare R hq hj (by positivity) hw⟩

#print axioms experiment
#print axioms every_direction
end QuantumLearning.Several.Fisher
