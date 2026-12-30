import LearnBridgeWeakSections

/-!
# Replacing either factor in a product of weakly converging tests
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {u : ℕ → Ω → ℂ} {v : ℕ → Y → ℂ} {f : Ω × Y → ℂ} {B C : ℝ}

def paired (μ : Measure Ω) (ν : Measure Y) (u : Ω → ℂ) (v : Y → ℂ) (f : Ω × Y → ℂ) :=
  ∫ p, u p.1 * v p.2 * f p ∂μ.prod ν

theorem paired_formula (hu : ∀ n, Measurable (u n)) (hb : ∀ n x, ‖u n x‖ ≤ B)
    (hv : ∀ n, Measurable (v n)) (hc : ∀ n y, ‖v n y‖ ≤ C)
    (hf : Integrable f (μ.prod ν)) (i j : ℕ) :
    paired μ ν (u i) (v j) f = ∫ y, v j y * sectionValue μ u f i y ∂ν := by
  have h : Integrable (fun p => v j p.2 * (u i p.1 * f p)) (μ.prod ν) :=
    (mixed hu hb hf i).bdd_mul ((hv j).comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => hc j p.2)
  refine Eq.trans ?_ ((integral_prod_symm _ h).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp
    ring
  simp only [sectionValue,integral_const_mul]

theorem Stable.paired_difference (h : Stable μ u)
    (hu : ∀ n, Measurable (u n)) (hb : ∀ n x, ‖u n x‖ ≤ B)
    (hv : ∀ n, Measurable (v n)) (hc : ∀ n y, ‖v n y‖ ≤ C) (hc' : 0 ≤ C)
    (hf : Integrable f (μ.prod ν)) {i j : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) (hj : Tendsto j atTop atTop) :
    Tendsto (fun n => paired μ ν (u (i n)) (v n) f - paired μ ν (u (j n)) (v n) f)
      atTop (𝓝 0) := by
  let G := fun n y => v n y * (sectionValue μ u f (i n) y - sectionValue μ u f (j n) y)
  let w := fun y => C * (B * (∫ x, ‖f (x,y)‖ ∂μ) + B * (∫ x, ‖f (x,y)‖ ∂μ))
  have hi' (n k : ℕ) : Integrable (fun y => v n y * sectionValue μ u f k y) ν :=
    ((mixed hu hb hf k).integral_prod_right).bdd_mul (hv n).aestronglyMeasurable
      (Eventually.of_forall (hc n))
  have hm (n) : AEStronglyMeasurable (G n) ν := by
    simp only [G,mul_sub]
    exact ((hi' n (i n)).sub (hi' n (j n))).aestronglyMeasurable
  have hw : Integrable w ν := by
    have h' := hf.integral_norm_prod_right.const_mul B
    exact (h'.add h').const_mul C
  have hle (n) : ∀ᵐ y ∂ν, ‖G n y‖ ≤ w y := by
    filter_upwards [hf.prod_left_ae] with y hy
    unfold G
    rw [norm_mul]
    exact mul_le_mul (hc _ _) ((norm_sub_le _ _).trans
      (add_le_add (section_bound hb hy _) (section_bound hb hy _))) (norm_nonneg _) hc'
  have hl : ∀ᵐ y ∂ν, Tendsto (fun n => G n y) atTop (𝓝 0) := by
    filter_upwards [hf.prod_left_ae] with y hy
    exact h.section_limit hy hc hi hj
  have hd := tendsto_integral_of_dominated_convergence w hm hw hle hl
  rw [integral_zero] at hd
  refine hd.congr fun n => ?_
  rw [paired_formula hu hb hv hc hf,paired_formula hu hb hv hc hf,
    ← integral_sub (hi' n _) (hi' n _)]
  simp only [G,mul_sub]

#print axioms Stable.paired_difference

end QuantumLearning.Calibration.Subsequence
