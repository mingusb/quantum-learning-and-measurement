import LearnBridgeDirectFinite
import LearnBridgeFeedbackBatches

/-!
# Summation of directed entropy budgets without a common support assumption
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct
open scoped Classical
open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

open Samples
variable [Fintype X] {P Q : Law X} {c : ℝ}

structure Paid (P Q : Law X) (c : ℝ) : Prop where
  ac : ∀ x, P.p x ≠ 0 → Q.p x ≠ 0
  upper : divergence P Q ≤ c

theorem Paid.of_kl [MeasurableSpace X] [MeasurableSingletonClass X] (hc : 0 ≤ c)
    (h : klDiv (record P) (record Q) ≤ ENNReal.ofReal c) : Paid P Q c := by
  have hk := (klDiv_ne_top_iff.mp ((lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne)).1
  rw [finite_kl P Q hk] at h
  exact ⟨fun x => mt ((Direct.ac P Q).mp hk x), (ENNReal.ofReal_le_ofReal_iff hc).mp h⟩

variable {T : Type} [Fintype T] [DecidableEq T] {U : T → Type} [∀ i, Fintype (U i)]

theorem Paid.product {P Q : ∀ i, Law (U i)} {c : T → ℝ}
    (h : ∀ i, Paid (P i) (Q i) (c i)) :
    Paid (independent P) (independent Q) (∑ i, c i) := by
  have hp (y : ∀ i, U i) (hy : (independent P).p y ≠ 0) (i : T) :
      (P i).p (y i) ≠ 0 := (prod_ne_zero_iff.mp hy) i (mem_univ i)
  refine ⟨fun y hy => prod_ne_zero_iff.mpr fun i _ => (h i).ac _ (hp y hy i),?_⟩
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := univ) fun i _ => (h i).upper)
  unfold divergence
  rw [← independent_sum P (fun i => ratio (P i) (Q i)),Law.avg,Law.avg]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (independent P).p y = 0
  · rw [hy,zero_mul,zero_mul]
  congr 1
  simp only [ratio,independent,← prod_div_distrib]
  exact Real.log_prod fun i _ => div_ne_zero (hp y hy i) ((h i).ac _ (hp y hy i))

variable {Z : Type} {S : Menu Z} {x y : Z} {k : ℕ}

def Rate (S : Menu Z) (x y : Z) (c : ℝ) :=
  ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P → Paid (P x) (P y) c

theorem Rate.batch (h : Rate S x y c) (D : Batch S k) :
    Paid (D.run x) (D.run y) (k*c) := by
  rw [show (k:ℝ)*c = ∑ _ : Fin k, c by simp]
  exact Paid.product (P := fun j => D.law j x) (Q := fun j => D.law j y)
    (fun j => h _ _ (D.allowed j))

#print axioms Paid.of_kl
#print axioms Rate.batch

end Direct
end QuantumLearning.Stationary.Info
