import LearnBridgeLabeled
import LearnBridgeLp

/-!
# Testing a product of contractions on arbitrary probability spaces
-/

open MeasureTheory Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {A : Chain X E} {v : E 0} {w : E n}

theorem measurable_coefficient (ha : Contracts A) (hm : pointwise A) (v : E 0) (w : E n) :
    Measurable (coefficient A v w) := by
  obtain ⟨L,hL⟩ := coefficient_approx ha hm v w
  exact measurable_of_tendsto_metrizable (fun k => labeled_measurable A v w (L k))
    (tendsto_pi_nhds.mpr hL)

theorem integral_coefficient (ha : Contracts A) (hm : pointwise A)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    Integrable (coefficient A v w) (Measure.pi μ) :=
  unit_integrable (measurable_coefficient ha hm _ _) (coefficient_unit ha hv hw)

theorem rate_mono {a b : ℝ} (n : ℕ) (ha : 0 ≤ a) (h : a ≤ b) : rate n a ≤ rate n b :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha h (by positivity)) (by positivity)

theorem rate_limit (n : ℕ) {b : ℕ → ℝ} {a : ℝ} (h : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun k => rate n (b k)) atTop (𝓝 (rate n a)) :=
  tendsto_const_nhds.mul (h.rpow_const (Or.inr (by positivity)))

variable [∀ i, CompleteSpace (E i)]

theorem product (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hn : 2 ≤ n) (ha : Contracts A) (hm : pointwise A)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    oneNorm μ (coefficient A v w) ≤ Real.sqrt (squareMean μ (coefficient A v w)) ∧
    Real.sqrt (squareMean μ (coefficient A v w)) ≤ rate n (iota μ (coefficient A v w)) := by
  obtain ⟨L, hL⟩ := coefficient_approx ha hm v w
  let G := fun k => labeled A v w (L k)
  let F := coefficient A v w
  have hG (k : ℕ) : Measurable (G k) := labeled_measurable _ _ _ _
  have hU (k : ℕ) : ∀ x, |G k x| ≤ 1 := labeled_unit ha hv hw _
  have hF : Measurable F := measurable_coefficient ha hm _ _
  have hV : ∀ x, |F x| ≤ 1 := coefficient_unit ha hv hw
  have hI : Integrable F (Measure.pi μ) := unit_integrable hF hV
  have hT : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (F x)) := hL
  have h₁ := oneNorm_limit μ hG hU hT
  have h₂ := (squareMean_limit μ hG hU hT).sqrt
  have h₃ := difference_limit μ hG hU hF hV hT
  have h₄ := (tendsto_const_nhds (x := iota μ F)).add h₃
  rw [add_zero] at h₄
  have hp (k : ℕ) := labeled_product μ hn ha hv hw (L k)
  refine ⟨le_of_tendsto_of_tendsto' h₁ h₂ (fun k => (hp k).1),
    le_of_tendsto_of_tendsto' h₂ (rate_limit n h₄) ?_⟩
  intro k
  have hi : Integrable (G k) (Measure.pi μ) := unit_integrable (hG k) (hU k)
  exact (hp k).2.trans (rate_mono n (iota_nonneg hi) (iota_sub hI hi))

#print axioms measurable_coefficient
#print axioms product

end QuantumLearning.ProductTest
