import LearnBridgeOperatorProduct

/-!
# The single-coordinate case and the first-norm estimate at all orders
-/

open MeasureTheory Finset
open scoped Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
open ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

def chooseSign (x : ℝ) := if x < 0 then (-1 : ℝ) else 1

theorem measurable_chooseSign : Measurable chooseSign :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

theorem chooseSign_one (x : ℝ) : |chooseSign x| ≤ 1 := by
  unfold chooseSign
  split <;> simp

theorem chooseSign_mul (x : ℝ) : x * chooseSign x = |x| := by
  unfold chooseSign
  split
  · rename_i h
    rw [abs_of_neg h, mul_neg, mul_one]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h), mul_one]

theorem single_test {Y : Fin 1 → Type*} [∀ i, MeasurableSpace (Y i)]
    {ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (ν i)]
    {F : (∀ i, Y i) → ℝ} (hf : Integrable F (Measure.pi ν)) (hm : Measurable F) :
    oneNorm ν F ≤ iota ν F := by
  let embed : Y 0 → ∀ i, Y i := fun x => Fin.cons x (fun i => Fin.elim0 i)
  have he : Measurable embed := by
    apply Measurable.of_eval
    intro i
    have hi : i = 0 := by omega
    subst i
    exact measurable_id
  let f : ∀ i, Y i → ℝ :=
    Fin.cons (fun x => chooseSign (F (embed x))) (fun i => Fin.elim0 i)
  have hf' : Legal f := by
    intro i
    have hi : i = 0 := by omega
    subst i
    exact ⟨measurable_chooseSign.comp (hm.comp he), fun _ => chooseSign_one _⟩
  have hp : oneNorm ν F = pairing ν F f := by
    unfold oneNorm pairing
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have hx : embed (x 0) = x := by
      funext i
      have hi : i = 0 := by omega
      subst i
      rfl
    change |F x| = F x * test f x
    rw [test, Fin.prod_univ_one]
    change |F x| = F x * chooseSign (F (embed (x 0)))
    rw [hx, chooseSign_mul]
  rw [hp]
  exact (le_abs_self _).trans (score_le hf hf')

theorem ordered_product {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {A : Chain X E} {v : E 0} {w : E n}
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hn : 1 ≤ n) (ha : Contracts A) (hm : pointwise A)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    oneNorm μ (coefficient A v w) ≤ rate n (iota μ (coefficient A v w)) := by
  rcases hn.eq_or_lt with he | hn
  · subst n
    have hi := integral_coefficient (μ := μ) ha hm hv hw
    refine (single_test hi (measurable_coefficient ha hm _ _)).trans ?_
    rw [rate, Nat.cast_one, div_one, Real.rpow_one]
    apply le_mul_of_one_le_left (iota_nonneg hi)
    exact Real.one_le_rpow (by linarith only [Real.one_le_exp zero_le_one]) (by positivity)
  obtain ⟨h₁,h₂⟩ := ProductTest.product μ hn ha hm hv hw
  exact h₁.trans h₂

#print axioms ordered_product

end QuantumLearning.Control
