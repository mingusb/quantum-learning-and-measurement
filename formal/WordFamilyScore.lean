import WordFamilyBase
import WordArmsDilution
import StreamFisherProgram
import FisherRegular

/-!
# The independent design and the phase design

The word score is the larger of the sum of restricted one-copy
information values and the square of the optimized phase score.
This is the quantity optimized over the list of permissible words.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily
open WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {slots : Ω → Finset ι} {S : Stream.Spaces n} {X D V U : ∀ i, Mat (n i)}
    {I : Finset ι} {M : ℝ}

def score (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) (I : Finset ι) : ℝ :=
  max (∑ i ∈ I, jStar (S i) (X i) (D i))
    ((Stream.rSigma (onWord I S) (onWord I X) (onWord I D))^2)

theorem score_nonneg (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) (I : Finset ι) :
    0 ≤ score S X D I :=
  (sq_nonneg _).trans (le_max_right _ _)

section Maximum
variable [Fintype Ω] [Nonempty Ω]

/-- The paper's M squared. The maximum is taken before choosing any
outcome family, so the bound also applies to the supremum of the laws. -/
def benchmark (slots : Ω → Finset ι) (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w => score S X D (slots w))

theorem score_le (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (X D : ∀ i, Mat (n i)) (w : Ω) :
    score S X D (slots w) ≤ benchmark slots S X D :=
  Finset.le_sup' (fun w => score S X D (slots w)) (Finset.mem_univ w)

theorem winning_word (slots : Ω → Finset ι) (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) :
    ∃ w, benchmark slots S X D = score S X D (slots w) := by
  obtain ⟨w,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun w => score S X D (slots w))
  exact ⟨w,he⟩

theorem benchmark_nonneg (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (X D : ∀ i, Mat (n i)) : 0 ≤ benchmark slots S X D := by
  obtain ⟨w,he⟩ := winning_word slots S X D
  rw [he]
  exact score_nonneg _ _ _ _

end Maximum

variable [∀ i, Nonempty (n i)]

theorem phase_of_score (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hm : 0 ≤ M) (h : score S X D I ≤ M^2) : ScoreCap I S X D M := by
  intro Z y hz hy
  have he : Stream.listLoss (onWord I X) (onWord I Z) = ∑ i ∈ I, y i := by
    rw [Stream.listLoss, ← Finset.sum_coe_sort I y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rp, onWord, onWord, (hz i i.property).2, Complex.ofReal_re]
    ring
  have hmem : onWord I Z ∈ Stream.phaseSet (onWord I S) (onWord I X) := by
    refine ⟨fun i => (hz i i.property).1,fun i => ?_,he.trans_le hy⟩
    rw [onWord, onWord, (hz i i.property).2, Complex.ofReal_im]
  have hs := Stream.score_le_sigma (V := onWord I S) (X := onWord I X)
    (fun i => hv i) (fun i => hx i) (onWord I D) hmem
  rw [Stream.phaseScore, he] at hs
  have hl : Stream.listSlope (onWord I D) (onWord I Z) = ∑ i ∈ I, (D i * Z i).trace.im :=
    Finset.sum_coe_sort I (fun i => (D i * Z i).trace.im)
  rw [hl] at hs
  exact hs.trans (le_of_sq_le_sq ((le_max_right _ _).trans h) hm)

theorem one_of_score (hv : ∀ i, traceless (S i)) (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)
    (h : score S X D I ≤ M^2) :
    4*(499/500) * (∑ i ∈ I, (Real.sqrt (jOne (S i) (X i) (D i))/2)^2) ≤ M^2 := by
  refine le_trans ?_ ((le_max_left _ _).trans h)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_pow, Real.sq_sqrt (jOne_nonneg (hv i) (hV i) (hD i))]
  linarith only [regular_fraction (hv i) (hV i) ⟨U i,hD i⟩]

end QuantumLearning.WordFamily

#print axioms QuantumLearning.WordFamily.winning_word
#print axioms QuantumLearning.WordFamily.phase_of_score
#print axioms QuantumLearning.WordFamily.one_of_score
