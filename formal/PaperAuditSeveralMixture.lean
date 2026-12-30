import PaperAuditSeveralAll

/-!
# The final experiment has a genuine linear derivative on the full parameter space
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports


variable {p r : ℕ} {A : Type}

def LinearResponse (Q : A → Params p → ℝ) :=
  ∀ i, ∃ d : Params p →L[ℝ] ℝ, ∀ v, HasDerivAt (StopBridge.line v (Q i)) (d v) 0

lemma lottery {J : Type} {Y : J → Type} {Q : ∀ i, Y i → Params p → ℝ} {w : J → ℝ}
    (h : ∀ i, LinearResponse (Q i)) : LinearResponse (mixed w Q) := by
  rintro ⟨i,x⟩
  obtain ⟨d,hd⟩ := h i x
  exact ⟨w i • d, fun v => (hd v).const_mul _⟩

variable {ι Ω : Type} {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [DecidableEq ι]
    {S : Stream.Spaces n} {f : Params p → ∀ i, Mat (n i)} {D : ∀ i, Params p →L[ℝ] Mat (n i)}
    {slots : Ω → Finset ι}
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)

include hf
lemma slopes (w : Ω) {Y : Type} (H : Y → Mat (Row n (slots w))) :
    LinearResponse (fixedLaw H (fun x => onWord (slots w) (f x))) :=
  fun j => ⟨response (onWord (slots w) (f 0)) (onWord (slots w) D) (H j),
    differentiated (f := fun x => onWord (slots w) (f x)) (D := onWord (slots w) D)
      (fun v i => hf v i) H j⟩

variable [Fintype A] {Q : A → Params p → ℝ}
lemma design (hq : Prepared slots S f D A Q) : LinearResponse Q := by
  cases hq with
  | separate v w d => exact slopes (slots := slots) hf w _
  | coherent v w d => exact slopes (slots := slots) hf w _

lemma draw (hq : Draw (Prepared slots S f D) A Q) : LinearResponse Q := by
  cases hq with
  | mix _ _ _ h => exact lottery fun i => design hf (h i)

lemma whole (hq : Randomized (Prepared slots S f D) r A Q) : LinearResponse Q := by
  cases hq with
  | choose _ h => exact lottery fun i => draw hf (h i)

#print axioms lottery
#print axioms slopes
#print axioms design
#print axioms draw
#print axioms whole
end QuantumLearning.Several.Fisher
