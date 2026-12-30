import WordFamilyDesign

/-!
# Information with adaptive selection of heterogeneous devices

All variables in the conclusion are ordinary classical information
values. The maximizing word is selected from its two design scores.
Both the word and the corresponding measurement stay fixed throughout
the experiment.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [DecidableEq ι]
    [∀ i, DecidableEq (n i)] {I : Finset ι} {slots : Ω → Finset ι}
    {S : Stream.Spaces n} {D : ∀ i, Mat (n i)}
    {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}
variable [Fintype Ω] [Nonempty Ω] [∀ i, Nonempty (n i)]

theorem lower (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    benchmark slots S (f t) D ≤ optimum slots S f t := by
  obtain ⟨w,he⟩ := winning_word slots S (f t) D
  obtain ⟨d⟩ := design hv ht hp hf (slots w)
  rw [he]
  exact d.score_le.trans (le_optimum hv ht hp hf (d.mem slots w))

/-- The full two-sided information inequality. The hypotheses impose
differentiability only at the interior point t. -/
theorem ten (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    benchmark slots S (f t) D ≤ optimum slots S f t ∧
    optimum slots S f t ≤ 10 * benchmark slots S (f t) D :=
  ⟨lower hv ht hp hf slots,upper hv ht hp hf slots⟩

/-- Any maximizing word and any admissible pair of attaining designs
give a single fixed experiment that retains at least one tenth. -/
theorem Design.guarantee (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) {w : Ω}
    (he : benchmark slots S (f t) D = score S (f t) D (slots w))
    (d : Design (slots w) S f D t) :
    d.earned ∈ values slots S f t ∧ benchmark slots S (f t) D ≤ d.earned ∧
    d.earned ≤ optimum slots S f t ∧ optimum slots S f t / 10 ≤ d.earned := by
  have hh := he.trans_le d.score_le
  have hm := d.mem slots w
  refine ⟨hm,hh,le_optimum hv ht hp hf hm,?_⟩
  linarith only [upper hv ht hp hf slots, hh]

theorem fixed_choice (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    ∃ (w : Ω) (d : Design (slots w) S f D t),
      benchmark slots S (f t) D = score S (f t) D (slots w) ∧
      d.earned ∈ values slots S f t ∧ benchmark slots S (f t) D ≤ d.earned ∧
      d.earned ≤ optimum slots S f t ∧ optimum slots S f t / 10 ≤ d.earned := by
  obtain ⟨w,he⟩ := winning_word slots S (f t) D
  obtain ⟨d⟩ := design hv ht hp hf (slots w)
  exact ⟨w,d,he,d.guarantee hv ht hp hf he⟩

theorem zero_iff (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    optimum slots S f t = 0 ↔ benchmark slots S (f t) D = 0 := by
  obtain ⟨hl,hu⟩ := ten hv ht hp hf slots
  have h := benchmark_nonneg slots S (f t) D
  constructor <;> intro he <;> linarith

end QuantumLearning.WordFamily

#print axioms QuantumLearning.WordFamily.lower
#print axioms QuantumLearning.WordFamily.ten
#print axioms QuantumLearning.WordFamily.Design.guarantee
#print axioms QuantumLearning.WordFamily.fixed_choice
#print axioms QuantumLearning.WordFamily.zero_iff
