import WordContourScalar

/-!
# Alignment of the two arms

The phase estimate uses a square identity. This avoids divisions by
the column parameter x and applies unchanged at x = 0 or |x| = 1.
-/

noncomputable section
namespace QuantumLearning.WordContour
open Finset

def overlap (l x : ℝ) : ℝ := Real.sqrt (1-l^2*x^2)

def loss (l : ℝ) : ℝ := 1 - Real.sqrt (1-l^2)

def ratio (l : ℝ) : ℝ := loss l / l

variable {l x : ℝ}

theorem loss_nonneg (l : ℝ) : 0 ≤ loss l :=
  sub_nonneg.mpr (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg l)))

private theorem overlap_bounds (hl : 0 < l) (hl' : l < 1) (hx : x^2 ≤ 1) :
    0 < Real.sqrt (1-l^2) ∧ Real.sqrt (1-l^2) ≤ overlap l x ∧
    overlap l x ≤ 1 ∧ (overlap l x)^2 = 1-l^2*x^2 := by
  have h : 0 < 1-l^2 := by nlinarith
  have h' : 1-l^2 ≤ 1-l^2*x^2 := by
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg l)]
  exact ⟨Real.sqrt_pos.mpr h, Real.sqrt_le_sqrt h',
    Real.sqrt_le_one.mpr (sub_le_self _ (by positivity)), Real.sq_sqrt (h.le.trans h')⟩

theorem chord (hl : 0 < l) (hl' : l < 1) (hx : x^2 ≤ 1) :
    1 - loss l*x^2 ≤ overlap l x := by
  obtain ⟨hv, hvu, _, hu⟩ := overlap_bounds hl hl' hx
  apply le_of_sq_le_sq _ (hv.le.trans hvu)
  rw [hu, loss]
  have he := Real.sq_sqrt (show 0 ≤ 1-l^2 by nlinarith)
  have h := mul_nonneg (sq_nonneg (1-Real.sqrt (1-l^2)))
    (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx))
  linarith only [h, congrArg (fun a : ℝ => a*x^2) he]

theorem ratio_sq (hl : 0 < l) (hl' : l < 1) :
    (ratio l)^2 = loss l / (1+Real.sqrt (1-l^2)) := by
  have he := Real.sq_sqrt (show 0 ≤ 1-l^2 by nlinarith)
  unfold ratio
  rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
  unfold loss
  linarith only [congrArg (fun a : ℝ => (1-Real.sqrt (1-l^2))*a) he]

/-- A stronger estimate with the column overlap in the denominator. -/
private theorem column_bound (hl : 0 < l) (hl' : l < 1) (hx : x^2 ≤ 1) :
    ((overlap l x)⁻¹ - 1) * Real.sqrt (1-x^2) ≤ loss l / (1+overlap l x) * |x| := by
  let u := overlap l x
  let v := Real.sqrt (1-l^2)
  obtain ⟨hv, hvu, _, hue⟩ := overlap_bounds hl hl' hx
  have hu : 0 < u := hv.trans_le hvu
  have he : v^2 = 1-l^2 := Real.sq_sqrt (by nlinarith)
  have hc : 0 ≤ 1-v := loss_nonneg l
  have hu2 : 1-u^2 = l^2*x^2 := by dsimp only [u]; linarith only [hue]
  have hu3 : u^2 - v^2 = l^2*(1-x^2) := by linarith only [hu2, he]
  have hb : (1-u^2)*Real.sqrt (1-x^2) ≤ u*(1-v)*|x| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hx), mul_pow, sq_abs]
    calc
      _ = (1-u^2)*(u^2-v^2)*x^2 := by rw [hu3, hu2]; ring
      _ ≤ (u*(1-v))^2*x^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        linarith only [sq_nonneg (u^2-v)]
  change (u⁻¹ - 1) * Real.sqrt (1-x^2) ≤ (1-v)/(1+u) * |x|
  field_simp
  linarith only [hb]

theorem alignment (hl : 0 < l) (hl' : l < 1) (hx : x^2 ≤ 1) :
    ((overlap l x)⁻¹ - 1) * Real.sqrt (1-x^2) ≤ (ratio l)^2 * |x| := by
  rw [ratio_sq hl hl']
  refine (column_bound hl hl' hx).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact div_le_div_of_nonneg_left (loss_nonneg _) (by positivity)
    (by linarith only [(overlap_bounds hl hl' hx).2.1])

variable {ι : Type*} [Fintype ι] {p t b X : ι → ℝ} {s d : ℝ}

/-- Weighted overlap, assuming the diagonal test in the dual seminorm. -/
theorem total_chord (hl : 0 < l) (hl' : l < 1) (hx : ∀ i, (X i)^2 ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hd : ∑ i, p i * (X i)^2 ≤ d^2) :
    1 - loss l * d^2 ≤ ∑ i, p i * overlap l (X i) := by
  calc
    _ ≤ ∑ i, p i * (1 - loss l * (X i)^2) := by
      simp only [mul_sub, mul_one, mul_left_comm (p _) (loss l), sum_sub_distrib,
        ← mul_sum, hm]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hd (loss_nonneg _)) _
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (chord hl hl' (hx i)) (hp i)

/-- Phase error after summation over the nominal columns. The entries of
t are the norms of the corresponding horizontal derivative columns. -/
theorem phase_error (hl : 0 < l) (hl' : l < 1) (hx : ∀ i, (X i)^2 ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, 0 ≤ t i)
    (hb : ∀ i, |b i| ≤ t i * Real.sqrt (p i * (1-(X i)^2)))
    (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hs' : ∑ i, (t i)^2 ≤ s^2) (hd' : ∑ i, p i * (X i)^2 ≤ d^2) :
    |l * ∑ i, b i - ∑ i, l / overlap l (X i) * b i| ≤ l * (ratio l)^2 * s * d := by
  rw [abs_sub_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, l * (ratio l)^2 * (t i * (Real.sqrt (p i) * |X i|)) := by
      apply sum_le_sum
      intro i _
      let u := overlap l (X i)
      obtain ⟨hv, hvu, hu', _⟩ := overlap_bounds hl hl' (hx i)
      have hu : 0 ≤ u⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ (hv.trans_le hvu)).mpr hu')
      have hi := alignment hl hl' (hx i)
      have hi' : |b i| ≤ t i * (Real.sqrt (p i) * Real.sqrt (1-(X i)^2)) := by
        rw [← Real.sqrt_mul (hp i)]
        exact hb i
      have he : l / u * b i - l * b i = l * (u⁻¹ - 1) * b i := by rw [div_eq_mul_inv]; ring
      rw [he, abs_mul, abs_of_nonneg (mul_nonneg hl.le hu)]
      refine (mul_le_mul_of_nonneg_left hi' (mul_nonneg hl.le hu)).trans ?_
      have h := mul_le_mul_of_nonneg_left hi
        (mul_nonneg (mul_nonneg hl.le (ht i)) (Real.sqrt_nonneg (p i)))
      dsimp only [u]
      linarith only [h]
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc (l * (ratio l)^2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_of_sq_le_sq _ (by positivity)
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      rw [mul_pow]
      apply mul_le_mul hs' _ (by positivity) (sq_nonneg s)
      simpa only [mul_pow, sq_abs, Real.sq_sqrt (hp _)] using hd'

end QuantumLearning.WordContour

#print axioms QuantumLearning.WordContour.chord
#print axioms QuantumLearning.WordContour.ratio_sq
#print axioms QuantumLearning.WordContour.alignment
#print axioms QuantumLearning.WordContour.total_chord
#print axioms QuantumLearning.WordContour.phase_error
