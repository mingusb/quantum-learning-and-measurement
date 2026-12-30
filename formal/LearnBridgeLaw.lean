import LearnBridgeUnbiased

/-!
# The probability law of the directional matrix report

Each shell contributes its weighted uniform measure pushed forward
by the explicit reporting map. This law is for the matrix t Z.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {i t : ℕ} {s : ℝ} {Q ρ : Mat D} {v : Vec D}

scoped instance matrixMeasurable (D : Type*) : MeasurableSpace (Mat D) := borel _
scoped instance matrixBorel (D : Type*) : BorelSpace (Mat D) := ⟨rfl⟩

def layerLaw (t i : ℕ) (ρ : Mat D) : Measure (Mat D) :=
  ((surface D i).withDensity (fun u => ENNReal.ofReal (angularWeight t i ρ u))).map
    (angularReport t i)

def reportLaw (t : ℕ) (ρ : Mat D) := ∑ i ∈ range t, layerLaw t i ρ

theorem layerLaw_int (t i : ℕ) (hρ : Mixed ρ) {f : Mat D → F} (hf : Continuous f) :
    Integrable f (layerLaw t i ρ) := by
  have hu := angularReport_continuous D t i
  have hw := angularWeight_continuous t i ρ
  rw [layerLaw, integrable_map_measure hf.aestronglyMeasurable hu.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hw.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (angularWeight_nonneg t i hρ _)]
  exact compact_int (hw.smul (hf.comp hu))

theorem layerLaw_integral (t i : ℕ) (hρ : Mixed ρ) {f : Mat D → F} (hf : Continuous f) :
    ∫ H, f H ∂layerLaw t i ρ =
      ∫ u, angularWeight t i ρ u • f (angularReport t i u) ∂surface D i := by
  have hu := angularReport_continuous D t i
  have hw := angularWeight_continuous t i ρ
  rw [layerLaw, integral_map hu.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (angularWeight_nonneg t i hρ _)]

theorem reportLaw_int (t : ℕ) (hρ : Mixed ρ) {f : Mat D → F} (hf : Continuous f) :
    Integrable f (reportLaw t ρ) :=
  integrable_finsetSum_measure.mpr fun i _ => layerLaw_int t i hρ hf

theorem reportLaw_integral (t : ℕ) (hρ : Mixed ρ) {f : Mat D → F} (hf : Continuous f) :
    ∫ H, f H ∂reportLaw t ρ =
      ∑ i ∈ range t, ∫ u, angularWeight t i ρ u • f (angularReport t i u) ∂surface D i := by
  rw [reportLaw, integral_finsetSum_measure (fun i _ => layerLaw_int t i hρ hf)]
  exact sum_congr rfl fun i _ => layerLaw_integral t i hρ hf

theorem reportLaw_prob (ht : 0 < t) (hρ : Mixed ρ) : IsProbabilityMeasure (reportLaw t ρ) := by
  constructor
  rw [← ENNReal.toReal_eq_one_iff]
  have h := reportLaw_integral t hρ (continuous_const (y := (1:ℝ)))
  simp only [integral_const, smul_eq_mul, mul_one] at h
  exact h.trans (angularWeight_sum ht hρ)

def centeredExp (t : ℕ) (Q ρ : Mat D) (s : ℝ) (H : Mat D) :=
  Real.exp (s * (mass Q H - t * mass Q ρ))

omit [Nonempty D] in
theorem centeredExp_continuous (t : ℕ) (Q ρ : Mat D) (s : ℝ) :
    Continuous (centeredExp t Q ρ s) :=
  ((continuous_const (y := s)).mul
    ((Lower.pairL Q).continuous.sub (continuous_const (y := t * mass Q ρ)))).rexp

theorem reportLaw_mgf (ht : 0 < t) (hρ : Mixed ρ) (hv : ‖v‖ = 1) (hs : |s| ≤ 1/4) :
    ∫ H, centeredExp t (ray v) ρ s H ∂reportLaw t ρ ≤
      Real.exp (16 * s^2 * (Real.sqrt t + t * mass (ray v) ρ)) := by
  rw [reportLaw_integral t hρ (centeredExp_continuous _ _ _ _)]
  simp_rw [smul_eq_mul, mul_comm (angularWeight _ _ _ _)]
  exact angular_mgf ht hρ hv hs

#print axioms reportLaw_prob
#print axioms reportLaw_mgf

end QuantumLearning.Block.Learn
