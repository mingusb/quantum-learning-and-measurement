import PaperAuditJointInformation
import PaperAuditJointSupport

/-!
# A joint tester can select a sequence while observing the devices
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
variable {Ω : Type} [Fintype Ω] {A : Ω → Type} [∀ w, Fintype (A w)]
    [DecidableEq ι] {slots : Ω → Finset ι} {H : ∀ w, A w → Mat (Row n (slots w))}

/-- Preserve the full classical record, including the chosen sequence. -/
def transcript (slots : Ω → Finset ι) (H : ∀ w, A w → Mat (Row n (slots w)))
    (f : E → ∀ i, Mat (n i)) (y : Σ w, A w) (x : E) :=
  rp (H y.1 y.2) (Stream.tensor (onWord (slots y.1) (f x)))

theorem regular (h : Test slots S H)
    (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) :
    StopBridge.Law (transcript slots H f) := by
  constructor
  · intro v
    constructor
    · exact fun y t => h.law_nonneg (f := fun t : ℝ => f (t • v)) (t := t)
        (hp (t • v)) y.1 y.2
    intro y
    exact (Stream.law_derivative (f := fun t : ℝ => onWord (slots y.1) (f (t • v)))
      (D := onWord (slots y.1) (fun i => D i v)) (fun i => hf v i) (H y.1) y.2).differentiableAt
  intro x
  rw [Fintype.sum_sigma]
  exact h.law_total (f := fun _ => f x) (t := 0) (hp x)

def envelope (slots : Ω → Finset ι) [Nonempty Ω] (S : Stream.Spaces n)
    (f : E → ∀ i, Mat (n i)) (D : ∀ i, E →L[ℝ] Mat (n i)) (v : E) :=
  benchmark slots S (f 0) (fun i => D i v)

theorem bounded [Nonempty Ω] [∀ i, Nonempty (n i)] (h : Test slots S H)
    (hv : ∀ i, traceless (S i)) (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) :
    LawBound (transcript slots H f) (fun v => 8.982 * envelope slots S f D v) := by
  refine ⟨regular h hp hf,?_⟩
  intro v
  have hi := information_cap h (f := fun t : ℝ => f (t • v)) (D := fun i => D i v) hv
    (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num)
    (fun t _ => hp (t • v)) (hf v)
  rw [zero_smul] at hi
  unfold StopFilter.information
  rw [Fintype.sum_sigma]
  exact hi

#print axioms regular
#print axioms bounded
end QuantumLearning.Several
