import PaperAuditJointCompetitor
import WordFamilyDesign

/-!
# Every possible choice describes a parameter-independent apparatus
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open StopBridge Reset.Precision
variable {ι E : Type} {n : ι → Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Stream.Spaces n} {f : E → ∀ i, Mat (n i)} {D : ∀ i, E →L[ℝ] Mat (n i)}
variable {Ω : Type} {A : Ω → Type} [∀ w, Fintype (A w)]
    [DecidableEq ι] {slots : Ω → Finset ι} {H : ∀ w, A w → Mat (Row n (slots w))}

/-- One apparatus chosen at zero. The search direction v belongs to the
design, never to the varying parameter x at the input to the apparatus. -/
inductive Prepared (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (f : E → ∀ i, Mat (n i)) (D : ∀ i, E →L[ℝ] Mat (n i)) :
    (Y : Type) → [Fintype Y] → (Y → E → ℝ) → Prop
  | separate (v : E) (w : Ω)
      (d : Design (slots w) S (fun t : ℝ => f (t • v)) (fun i => D i v) 0) :
      Prepared slots S f D _
        (fixedLaw (Stream.independent d.G) (fun x => onWord (slots w) (f x)))
  | coherent (v : E) (w : Ω)
      (d : Design (slots w) S (fun t : ℝ => f (t • v)) (fun i => D i v) 0) :
      Prepared slots S f D _
        (fixedLaw (Stream.bitEffects d.P d.Q) (fun x => onWord (slots w) (f x)))

variable [FiniteDimensional ℝ E]
theorem earned_response (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) (v : E) (w : Ω)
    (d : Design (slots w) S (fun t : ℝ => f (t • v)) (fun i => D i v) 0) :
    ∃ z ∈ attainable (Prepared slots S f D), √d.earned ≤ z v := by
  unfold Design.earned
  split
  · exact supports_law (S := onWord (slots w) S) (D := onWord (slots w) D)
      (f := fun x => onWord (slots w) (f x)) (fun x i => hp x i) (fun v i => hf v i)
      d.product_pos d.product_total (Prepared.separate v w d) v
  · exact supports_law (S := onWord (slots w) S) (D := onWord (slots w) D)
      (f := fun x => onWord (slots w) (f x)) (fun x i => hp x i) (fun v i => hf v i)
      d.parity.test.bit_test.1 d.parity.test.bit_test.2 (Prepared.coherent v w d) v

#print axioms earned_response
end QuantumLearning.Several
