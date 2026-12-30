import StopBridgeShiftSharp
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

def aperture (r : ℝ) := 0 < r ∧ r ≤ π/2

def segment (r : ℝ) := Set.Ioc (2*r) (2*π-2*r)

theorem aperture.ordered (hr : aperture r) : 2*r ≤ 2*π-2*r := by
  linarith [hr.2]

theorem aperture.subset (hr : aperture r) : segment r ⊆ Set.Ioc 0 (2*π) := by
  exact Set.Ioc_subset_Ioc (by linarith [hr.1]) (by linarith [hr.1])

theorem gap_half (t : ℝ) : gap t = 2*sin (t/2)^2 := by
  have hc := cos_two_mul' (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  unfold gap
  linarith [sin_sq_add_cos_sq (t/2)]

theorem chord_sq (t : ℝ) : ‖circle t - 1‖^2 = 4*sin (t/2)^2 := by
  have hh := denominator t 1
  rw [Complex.ofReal_one,gap_half] at hh
  linarith

theorem chord (ht : t ∈ Set.Icc 0 (2*π)) : ‖circle t - 1‖ = 2*sin (t/2) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t/2 by linarith [ht.1]) (by linarith [ht.2])
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [chord_sq]
  ring

theorem aperture.qualifies (hr : aperture r) (ht : t ∈ segment r) :
    2*sin r ≤ ‖circle t - 1‖ := by
  rw [chord (Set.Ioc_subset_Icc_self (hr.subset ht))]
  obtain ⟨ha,hb⟩ := ht
  have h : -(π / 2) ≤ r := by linarith [pi_pos,hr.1]
  rcases le_total (t/2) (π/2) with ht | ht
  · exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two h ht (by linarith)) (by norm_num)
  nth_rw 1 [← sin_pi_sub (t/2)]
  exact mul_le_mul_of_nonneg_left
    (sin_le_sin_of_le_of_le_pi_div_two h (by linarith) (by linarith)) (by norm_num)

theorem segment_far (ht : t ∈ segment (π/4)) : cos t ≤ 0 := by
  exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])

#print axioms chord
#print axioms aperture.qualifies
#print axioms segment_far
end Phase.Certification.Integrated
