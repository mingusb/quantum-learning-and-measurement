import LearnBridgeFeedbackCalibration
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The pairing with an integrable test for a uniformly bounded scalar coefficient
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {I : Type} {Y : I → Type} [∀ i, MeasurableSpace (Y i)]
    {ν : ∀ i, Measure (Y i)} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : ℝ}

def test (μ : Measure Ω) (u : Ω → ℂ) (f : Lp ℂ 1 μ) :=
  ∫ x, u x * f x ∂μ

theorem integrable {u : Ω → ℂ} (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ C)
    (f : Lp ℂ 1 μ) : Integrable (fun x => u x * f x) μ :=
  (L1.integrable_coeFn f).bdd_mul hu.aestronglyMeasurable (Eventually.of_forall hb)

theorem bound {u : Ω → ℂ} (hb : ∀ x, ‖u x‖ ≤ C) (f : Lp ℂ 1 μ) :
    ‖test μ u f‖ ≤ C * ‖f‖ := by
  have he (x : Ω) : ‖u x * f x‖ ≤ C * ‖f x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  refine (norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.const_mul C)
    (Eventually.of_forall he)).trans_eq ?_
  rw [integral_const_mul,L1.norm_eq_integral_norm]

theorem change {u : Ω → ℂ} (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ C)
    (f g : Lp ℂ 1 μ) : dist (test μ u f) (test μ u g) ≤ C * dist f g := by
  rw [dist_eq_norm,dist_eq_norm]
  refine le_trans (le_of_eq (congrArg norm ?_)) (bound hb (f-g))
  rw [test,test,test,← integral_sub (integrable hu hb f) (integrable hu hb g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx,Pi.sub_apply,mul_sub]

theorem complete {u : ℕ → Ω → ℂ} (hc : 0 ≤ C)
    (hu : ∀ n, Measurable (u n)) (hb : ∀ n x, ‖u n x‖ ≤ C)
    (f : Lp ℂ 1 μ) {D : ℕ → Lp ℂ 1 μ} (hd : DenseRange D)
    (ht : ∀ k, CauchySeq (fun n => test μ (u n) (D k))) :
    CauchySeq (fun n => test μ (u n) f) := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε he
  obtain ⟨k,hk⟩ := hd.exists_dist_lt f (show 0 < ε/3/(C+1) by positivity)
  have hv : C * dist f (D k) < ε/3 := by
    have hi := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hk
    linarith [dist_nonneg (x := f) (y := D k)]
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (ht k) (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  refine (dist_triangle4 _ (test μ (u m) (D k)) (test μ (u n) (D k)) _).trans_lt ?_
  rw [dist_comm (test μ (u n) (D k)) (test μ (u n) f)]
  exact (add_lt_add (add_lt_add ((change (hu m) (hb m) _ _).trans_lt hv)
    (hN m hm n hn)) ((change (hu n) (hb n) _ _).trans_lt hv)).trans_eq (by ring)

#print axioms change
#print axioms complete

end QuantumLearning.Calibration.Subsequence
