import WordBinaryProduct
import StreamFisherBit

/-!
# A single normalized cross block at each site

Phase rotations and a convex combination of two positive tester blocks
realize the fitted coherence. The total tester F may be chosen freely
at each site. The result fixes the entire product before either input
is observed.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordBinary

section Site

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {X Y F W : Mat n} {u : ℝ} {c d : ℂ}

theorem phase_decompose (x : ℂ) :
    ∃ p : ℂ, p * conj p = 1 ∧ (‖x‖ : ℂ) * p = x := by
  obtain ⟨v, hv, he⟩ := Phase.align x
  refine ⟨conj v, ?_, ?_⟩
  · rw [starRingEnd_self_apply, mul_comm, hv]
  rw [← he, mul_right_comm, hv, one_mul]

theorem balanced {x y : ℂ} (hf : cross V F) (hw : cross V W) (he : ‖x‖ + ‖y‖ = 1) :
    cross V (x • F + y • W) := by
  obtain ⟨p, hp, hx⟩ := phase_decompose x
  obtain ⟨q, hq, hy⟩ := phase_decompose y
  have h := (hf.rotate hp).mix (hw.rotate hq) (norm_nonneg x) (norm_nonneg y) he
  rwa [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, hx, hy] at h

def fit (u : ℝ) (c d : ℂ) (F W : Mat n) : Mat n :=
  (A u c d / (N u c d : ℂ)) • F + (B u d / (N u c d : ℂ)) • W

theorem fit_cross (hp : Pair c d) (hf : tester V F) (hw : cross V W) (u : ℝ) :
    cross V (fit u c d F W) := by
  have hn := zero_lt_one.trans_le (hp.one_le u)
  refine balanced hf.cross_self hw ?_
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, ← add_div]
  exact div_self hn.ne'

theorem fit_trace (hx : proc V X) (hf : tester V F) (W : Mat n) (u : ℝ) (c d : ℂ) :
    (X * fit u c d F W).trace = affine u c d (X * W).trace := by
  rw [fit, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add,
    trace_smul, trace_smul, hf.2 _ hx, smul_eq_mul, smul_eq_mul, affine]
  ring

def center (X Y W : Mat n) : ℂ := (mid X Y * W).trace

def half (X Y W : Mat n) : ℂ := ((Y - X) * W).trace / 2

omit [DecidableEq n] in
theorem pair_plus (X Y W : Mat n) :
    center X Y W + half X Y W = (Y * W).trace := by
  rw [center, half, mid_trace, Matrix.sub_mul, trace_sub]
  ring

omit [DecidableEq n] in
theorem pair_minus (X Y W : Mat n) :
    center X Y W - half X Y W = (X * W).trace := by
  rw [center, half, mid_trace, Matrix.sub_mul, trace_sub]
  ring

theorem pair_of_cross (hx : proc V X) (hy : proc V Y) (hw : cross V W) :
    Pair (center X Y W) (half X Y W) := by
  constructor
  · rw [pair_plus]
    exact hw.disk hy
  · rw [pair_minus]
    exact hw.disk hx

theorem fitted_site (hx : proc V X) (hy : proc V Y) (hf : tester V F)
    (hw : cross V W) (u : ℝ) :
    let c := center X Y W
    let d := half X Y W
    let Z := fit u c d F W
    cross V Z ∧ (Y * Z).trace = Complex.exp (u * d) / N u c d ∧
      (X * Z).trace = Complex.exp (-(u * d)) / N u c d := by
  dsimp only
  refine ⟨fit_cross (pair_of_cross hx hy hw) hf hw u, ?_, ?_⟩
  · rw [fit_trace hy hf, ← pair_plus, (affine_pair _ _ _).1]
  · rw [fit_trace hx hf, ← pair_minus, (affine_pair _ _ _).2]

end Site

section Sequence

variable {ι : Type} [Fintype ι] {n : ι → Type} [∀ i, Fintype (n i)]
  {X Y W F : ∀ i, Mat (n i)}

def centers (X Y W : ∀ i, Mat (n i)) := fun i => center (X i) (Y i) (W i)

def halves (X Y W : ∀ i, Mat (n i)) := fun i => half (X i) (Y i) (W i)

def design (X Y W F : ∀ i, Mat (n i)) : ∀ i, Mat (n i) :=
  let c := centers X Y W
  let d := halves X Y W
  fun i => fit (setting c d) (c i) (d i) (F i) (W i)

theorem score_eq (X Y W : ∀ i, Mat (n i)) :
    score (centers X Y W) (halves X Y W) = Stream.binaryScore X Y W := by
  have he : (∑ i, halves X Y W i) = Stream.binaryContrast X Y W / 2 := by
    simp only [halves, half, Stream.binaryContrast, div_eq_mul_inv, Finset.sum_mul]
  rw [score, he, norm_div, Complex.norm_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

variable [∀ i, DecidableEq (n i)] {V : Stream.Spaces n}

theorem design_cross (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hw : ∀ i, cross (V i) (W i)) (hf : ∀ i, tester (V i) (F i)) :
    ∀ i, cross (V i) (design X Y W F i) :=
  fun i => fit_cross (pair_of_cross (hx i) (hy i) (hw i)) (hf i) (hw i) _

theorem design_gap (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hf : ∀ i, tester (V i) (F i)) (W : ∀ i, Mat (n i)) :
    ‖(∏ i, (Y i * design X Y W F i).trace) - ∏ i, (X i * design X Y W F i).trace‖ / 2 =
      gap (setting (centers X Y W) (halves X Y W)) (centers X Y W) (halves X Y W) := by
  simp only [design, gap, centers, halves, pair_plus, pair_minus, fit_trace (hx _) (hf _),
    fit_trace (hy _) (hf _)]

theorem design_sixth {κ T : ℝ} (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hw : ∀ i, cross (V i) (W i)) (hf : ∀ i, tester (V i) (F i))
    (hs : 63 / 64 * κ ≤ Stream.binaryScore X Y W) (ht : T ≤ min 1 (21 / 32 * κ)) :
    (∀ i, cross (V i) (design X Y W F i)) ∧
      T / 6 ≤ ‖(∏ i, (Y i * design X Y W F i).trace) -
        ∏ i, (X i * design X Y W F i).trace‖ / 2 := by
  refine ⟨design_cross hx hy hw hf, ?_⟩
  rw [design_gap hx hy hf]
  rw [← score_eq] at hs
  exact sixth (fun i => pair_of_cross (hx i) (hy i) (hw i)) hs ht

end Sequence

#print axioms phase_decompose
#print axioms balanced
#print axioms fit_cross
#print axioms fit_trace
#print axioms fitted_site
#print axioms score_eq
#print axioms design_cross
#print axioms design_gap
#print axioms design_sixth

end QuantumLearning.WordBinary
