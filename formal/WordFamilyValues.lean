import WordFamilyUpper

/-!
# Supremum of ordinary information over all finite records

The experiment can use a different finite outcome set at every word.
A fixed-word experiment is a special case by assigning zero effects
to all other words.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

variable {ι Ω : Type} {n : ι → Type} {A : Ω → Type}
    [Fintype Ω] [∀ i, Fintype (n i)] [DecidableEq ι] [∀ i, DecidableEq (n i)]
    {slots : Ω → Finset ι} {S : Stream.Spaces n} {D : ∀ i, Mat (n i)}
    {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}

def values (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (f : ℝ → ∀ i, Mat (n i)) (t : ℝ) : Set ℝ :=
  {j | ∃ (A : Ω → Type) (a : ∀ w, Fintype (A w)),
    letI := a
    ∃ H : ∀ w, A w → Mat (Row n (slots w)), Test slots S H ∧
      information slots H f t = j}

def optimum (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (f : ℝ → ∀ i, Mat (n i)) (t : ℝ) : ℝ :=
  sSup (values slots S f t)

theorem Test.mem [a : ∀ w, Fintype (A w)] {H : ∀ w, A w → Mat (Row n (slots w))}
    (h : Test slots S H) (f : ℝ → ∀ i, Mat (n i)) (t : ℝ) :
    information slots H f t ∈ values slots S f t :=
  ⟨A,a,H,h,rfl⟩

/-- No adaptivity is required to implement an experiment on one word. -/
theorem single_mem {E : Type} [Fintype E] (slots : Ω → Finset ι) (w : Ω)
    (f : ℝ → ∀ i, Mat (n i)) (t : ℝ) {G : E → Mat (Row n (slots w))}
    (hg : ∀ y, (G y).PosSemidef)
    (hn : Stream.normalized (onWord (slots w) S) (∑ y, G y)) :
    Stream.lawInformation G (fun x => onWord (slots w) (f x)) t ∈ values slots S f t := by
  classical
  let H : ∀ v, E → Mat (Row n (slots v)) := Pi.single w G
  have he : H w = G := Pi.single_eq_same _ _
  have hz (v : Ω) (hv : v ≠ w) : H v = 0 := Pi.single_eq_of_ne hv _
  have h : Test slots S H := by
    constructor
    · intro v y
      by_cases hv : v = w
      · subst v; rw [he]; exact hg y
      · rw [hz v hv, Pi.zero_apply]; exact PosSemidef.zero
    · intro Y hy
      rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _), he,
        ← trace_sum, ← Matrix.sum_mul]
      · exact hn (onWord (slots w) Y) (fun i => hy i)
      · intro v _ hv
        simp only [hz v hv, Pi.zero_apply, Matrix.zero_mul, trace_zero, Finset.sum_const_zero]
  have hi : information slots H f t =
      Stream.lawInformation G (fun x => onWord (slots w) (f x)) t := by
    rw [information, Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
    · unfold law
      rw [he]
      rfl
    · intro v _ hv
      simp [law, hz v hv, rp]
  exact hi ▸ h.mem f t

variable [Nonempty Ω] [∀ i, Nonempty (n i)]

theorem bound_values (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    10 * benchmark slots S (f t) D ∈ upperBounds (values slots S f t) := by
  rintro _ ⟨_,_,H,h,rfl⟩
  exact h.information_le hv ht hp hf

/-- No exchange between optimization and differentiation is needed.
Every test is held fixed as its outcome law is differentiated. -/
theorem upper (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    optimum slots S f t ≤ 10 * benchmark slots S (f t) D :=
  Real.sSup_le (fun _ h => bound_values hv ht hp hf slots h)
    (mul_nonneg (by norm_num) (benchmark_nonneg slots S (f t) D))

theorem le_optimum (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) {j : ℝ}
    (h : j ∈ values slots S f t) : j ≤ optimum slots S f t :=
  le_csSup ⟨_,bound_values hv ht hp hf slots⟩ h

end QuantumLearning.WordFamily

#print axioms QuantumLearning.WordFamily.Test.mem
#print axioms QuantumLearning.WordFamily.single_mem
#print axioms QuantumLearning.WordFamily.bound_values
#print axioms QuantumLearning.WordFamily.upper
#print axioms QuantumLearning.WordFamily.le_optimum
