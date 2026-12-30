import PaperAuditNineTest
import WordFamilyTen

/-!
# One fixed experiment retains at least one ninth of optimal scalar information
-/

noncomputable section
namespace QuantumLearning.Nine

open _root_.Phase _root_.Phase.Metrology Matrix WordArms WordContour WordFamily
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [DecidableEq ι]
    [∀ i, DecidableEq (n i)] {I : Finset ι} {slots : Ω → Finset ι}
    {S : Stream.Spaces n} {D : ∀ i, Mat (n i)}
    {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}
variable [Fintype Ω] [Nonempty Ω] [∀ i, Nonempty (n i)]

theorem nine_values (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    9 * benchmark slots S (f t) D ∈ upperBounds (values slots S f t) := by
  rintro _ ⟨_,_,H,h,rfl⟩
  exact information_le_nine h hv ht hp hf

/-- No exchange between optimization and differentiation is needed.
Every test is held fixed as its outcome law is differentiated. -/
theorem upper_nine (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    optimum slots S f t ≤ 9 * benchmark slots S (f t) D :=
  Real.sSup_le (fun _ h => nine_values hv ht hp hf slots h)
    (mul_nonneg (by norm_num) (benchmark_nonneg slots S (f t) D))

/-- The full two-sided information inequality. The hypotheses impose
differentiability only at the interior point t. -/
theorem nine (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    benchmark slots S (f t) D ≤ optimum slots S f t ∧
    optimum slots S f t ≤ 9 * benchmark slots S (f t) D :=
  ⟨lower hv ht hp hf slots,upper_nine hv ht hp hf slots⟩

/-- Any maximizing word and any admissible pair of attaining designs
give a single fixed experiment that retains at least one ninth. -/
theorem guarantee_nine (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) {w : Ω}
    (he : benchmark slots S (f t) D = score S (f t) D (slots w))
    (d : Design (slots w) S f D t) :
    d.earned ∈ values slots S f t ∧ benchmark slots S (f t) D ≤ d.earned ∧
    d.earned ≤ optimum slots S f t ∧ optimum slots S f t / 9 ≤ d.earned := by
  have hh := he.trans_le d.score_le
  have hm := d.mem slots w
  refine ⟨hm,hh,le_optimum hv ht hp hf hm,?_⟩
  linarith only [upper_nine hv ht hp hf slots, hh]

theorem fixed_choice_nine (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    ∃ (w : Ω) (d : Design (slots w) S f D t),
      benchmark slots S (f t) D = score S (f t) D (slots w) ∧
      d.earned ∈ values slots S f t ∧ benchmark slots S (f t) D ≤ d.earned ∧
      d.earned ≤ optimum slots S f t ∧ optimum slots S f t / 9 ≤ d.earned := by
  obtain ⟨w,he⟩ := winning_word slots S (f t) D
  obtain ⟨d⟩ := design hv ht hp hf (slots w)
  exact ⟨w,d,he,guarantee_nine hv ht hp hf he d⟩

#print axioms nine_values
#print axioms upper_nine
#print axioms nine
#print axioms guarantee_nine
#print axioms fixed_choice_nine
end QuantumLearning.Nine
