import WordFamilyAmplitude
import WordFamilyScore

/-!
# The factor ten for a family normalized only in total

Starting from one admissible lift per slot, choose a common velocity
and take the direct sum of all word amplitudes. The word score finances
the two scalar bounds of the contour argument. The limit at vanishing
benchmark uses the same experiment at every radius.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily
open WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} {A : Ω → Type}
    {slots : Ω → Finset ι} {S : Stream.Spaces n} {X D V U : ∀ i, Mat (n i)}
    {H : ∀ w, A w → Mat (Row n (slots w))}
    {B T : ∀ w, Mat (Row n (slots w))}
variable [Fintype Ω] [∀ w, Fintype (A w)] [∀ i, Fintype (n i)]
    [DecidableEq ι] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
variable {M : ℝ}

/-- Build the entire contour certificate from the actual positive effects,
without auxiliary assumptions on branch probabilities or derivatives. -/
theorem Test.certificate (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    (hM : 0 < M) (hm : ∀ w, score S X D (slots w) ≤ M^2) :
    ∃ (W : ∀ i, Mat (n i)) (B : ∀ w, Mat (Row n (slots w))),
      (∀ i, D i = W i * (V i)ᴴ + V i * (W i)ᴴ) ∧
      (∀ w, (B w)ᴴ * B w = ∑ y, H w y) ∧
      Certificate slots M (fisher slots H X D) (amplitude slots B V W) := by
  have h0 (i : ι) (F : Mat (n i)) (hf : tester (S i) F) : (D i * F).trace = 0 := by
    rw [trace_mul_comm, ← trace_real hf.1.isHermitian (Stream.tangent_hermitian hD i),
      hr i F hf, Complex.ofReal_zero]
  obtain ⟨W,K,d,hw,hk,_,ha,hy⟩ := assignment (slots := slots) hv hx hV
    (fun i => ⟨U i,hD i⟩) h0 hM (fun w => phase_of_score hv hx hM.le (hm w))
  obtain ⟨B,hb⟩ := factors h.total_psd
  refine ⟨W,B,hw,hb,amplitude_entire slots B V W,h.nominal hx hV hb W,
    h.derivative_bound hV hw hb,K,_,d,hk,fun w => one_of_score hv hV hD (hm w),ha,?_⟩
  intro z
  obtain ⟨Y,hY⟩ := hy z
  have hz := h.weighted_norm (V := V) (U := W) (Y := Y) (z := z)
    (a := fun i => 1+angular (1/M) z*K i) hb (fun i => (hY i).1) (fun i => (hY i).2)
  simpa only [angular, Complex.ofReal_div, Complex.ofReal_one] using hz

theorem Test.fisher_lt (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    (hM : 0 < M) (hm : ∀ w, score S X D (slots w) ≤ M^2) :
    fisher slots H X D < 10*M^2 := by
  obtain ⟨_,_,_,_,hc⟩ := h.certificate hv hx hV hD hr hM hm
  exact test_bound hM hc

theorem Test.fisher_le (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    (hM : 0 ≤ M) (hm : ∀ w, score S X D (slots w) ≤ M^2) :
    fisher slots H X D ≤ 10*M^2 := by
  apply test_bound_limit (slots := slots) (E := Space (fun w => Row n (slots w))) hM
  intro m h'
  obtain ⟨W,B,_,_,hc⟩ := h.certificate hv hx hV hD hr (hM.trans_lt h')
    (fun w => (hm w).trans (pow_le_pow_left₀ hM h'.le 2))
  exact ⟨amplitude slots B V W,hc⟩

/-- Upper bound for ordinary differentiated outcome laws, including
singular processes and words of probability zero. -/
theorem Test.information_le [Nonempty Ω] (h : Test slots S H)
    {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}
    (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    information slots H f t ≤ 10 * benchmark slots S (f t) D := by
  obtain ⟨V,U,hV,hD,hr⟩ := Stream.curve_data ht hp hf
  have he := Real.sq_sqrt (benchmark_nonneg slots S (f t) D)
  have h' := h.fisher_le hv (hp t ht) hV hD hr (Real.sqrt_nonneg _)
    (fun w => (score_le slots S (f t) D w).trans_eq he.symm)
  rwa [he, ← h.information_eq (hp t ht) hf] at h'

end QuantumLearning.WordFamily

#print axioms QuantumLearning.WordFamily.Test.certificate
#print axioms QuantumLearning.WordFamily.Test.fisher_lt
#print axioms QuantumLearning.WordFamily.Test.fisher_le
#print axioms QuantumLearning.WordFamily.Test.information_le
