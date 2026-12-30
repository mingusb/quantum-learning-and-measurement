import LearnBridgePush

/-!
# Scalar product tests and their exact supremum
-/

open MeasureTheory Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)}

def Legal (g : ∀ i, X i → ℝ) :=
  ∀ i, Measurable (g i) ∧ ∀ x, |g i x| ≤ 1

theorem Legal.measurable {g : ∀ i, X i → ℝ} (hg : Legal g) :
    Measurable (test g) := by
  unfold test
  exact Finset.measurable_prod _ (fun i _ => (hg i).1.comp (measurable_pi_apply i))

theorem Legal.small {g : ∀ i, X i → ℝ} (hg : Legal g) (x : ∀ i, X i) :
    |test g x| ≤ 1 := test_abs (fun i => (hg i).2) x

def pairing (μ : ∀ i, Measure (X i)) (F : (∀ i, X i) → ℝ) (g : ∀ i, X i → ℝ) :=
  ∫ x, F x * test g x ∂Measure.pi μ

def scores (μ : ∀ i, Measure (X i)) (F : (∀ i, X i) → ℝ) :=
  {r : ℝ | ∃ g, Legal g ∧ r = |pairing μ F g|}

def iota (μ : ∀ i, Measure (X i)) (F : (∀ i, X i) → ℝ) := sSup (scores μ F)

def oneNorm (μ : ∀ i, Measure (X i)) (F : (∀ i, X i) → ℝ) :=
  ∫ x, |F x| ∂Measure.pi μ

def squareMean (μ : ∀ i, Measure (X i)) (F : (∀ i, X i) → ℝ) :=
  ∫ x, (F x)^2 ∂Measure.pi μ

variable {F H : (∀ i, X i) → ℝ} {g : ∀ i, X i → ℝ}

theorem Legal.integrable (hg : Legal g) (hf : Integrable F (Measure.pi μ)) :
    Integrable (fun x => F x * test g x) (Measure.pi μ) := by
  simp_rw [mul_comm (F _)]
  exact hf.bdd_mul hg.measurable.aestronglyMeasurable (Eventually.of_forall
    fun x => (Real.norm_eq_abs _).trans_le (hg.small x))

theorem pair_le (hf : Integrable F (Measure.pi μ)) (hg : Legal g) :
    |pairing μ F g| ≤ oneNorm μ F := by
  rw [pairing, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (hg.integrable hf).norm hf.abs ?_)
  intro x
  dsimp only
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg.small x)

theorem score_le (hf : Integrable F (Measure.pi μ)) (hg : Legal g) :
    |pairing μ F g| ≤ iota μ F := by
  apply le_csSup _ (show |pairing μ F g| ∈ scores μ F from ⟨g, hg, rfl⟩)
  refine ⟨oneNorm μ F, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  exact pair_le hf hg

theorem iota_nonneg (hf : Integrable F (Measure.pi μ)) :
    0 ≤ iota μ F := (abs_nonneg _).trans
  (score_le hf (g := fun _ _ => 1) (fun _ => ⟨measurable_const, fun _ => by simp⟩))

theorem iota_le {c : ℝ} (h : ∀ g, Legal g → |pairing μ F g| ≤ c) :
    iota μ F ≤ c := by
  refine csSup_le ?_ ?_
  · exact ⟨_, (fun _ _ => 1), fun _ => ⟨measurable_const, fun _ => by simp⟩, rfl⟩
  · rintro r ⟨g, hg, rfl⟩
    exact h g hg

theorem pair_sub (hf : Integrable F (Measure.pi μ)) (hh : Integrable H (Measure.pi μ))
    (hg : Legal g) :
    pairing μ (fun x => H x - F x) g = pairing μ H g - pairing μ F g := by
  simp only [pairing, sub_mul]
  rw [integral_sub (hg.integrable hh) (hg.integrable hf)]

theorem iota_sub (hf : Integrable F (Measure.pi μ)) (hh : Integrable H (Measure.pi μ)) :
    iota μ H ≤ iota μ F + oneNorm μ (fun x => H x - F x) := by
  apply iota_le
  intro g hg
  have ht := pair_le (F := fun x => H x - F x) (hh.sub hf) hg
  rw [pair_sub hf hh hg] at ht
  refine le_trans ?_ (add_le_add (score_le hf hg) ht)
  simpa only [add_sub_cancel] using abs_add_le (pairing μ F g)
    (pairing μ H g - pairing μ F g)

#print axioms score_le
#print axioms iota_sub

end QuantumLearning.ProductTest
