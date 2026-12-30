import StopBridgeSLD

/-!
# Merging records and calibrating the mean

Branches can be arbitrary subprobabilities on a common output alphabet.
The inequalities are for actual probability derivatives, including
when the likelihood of some records is zero at the nominal point.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

variable {ι Ω : Type} [Fintype ι] [Fintype Ω] {P : Ω → ℝ → ℝ}

structure Smooth (P : Ω → ℝ → ℝ) : Prop where
  nonneg : ∀ y t, 0 ≤ P y t
  diff : ∀ y, DifferentiableAt ℝ (P y) 0

omit [Fintype Ω] in
theorem Smooth.null (h : Smooth P) (y : Ω) (hz : P y 0 = 0) :
    deriv (P y) 0 = 0 := by
  have hm : IsLocalMin (P y) 0 :=
    Filter.Eventually.of_forall fun t => hz.trans_le (h.nonneg y t)
  exact hm.hasDerivAt_eq_zero (h.diff y).hasDerivAt

theorem Smooth.information (h : Smooth P) : StopFilter.information P =
    ∑ y, deriv (P y) 0 ^ 2 / P y 0 := by
  refine sum_congr rfl fun y _ => ?_
  rw [StopFilter.contribution]
  rcases (h.nonneg y 0).eq_or_lt with he | hp
  · rw [← he,ite_eq_right (lt_irrefl _),div_zero]
  rw [ite_eq_left hp]

theorem Smooth.information_nonneg (h : Smooth P) : 0 ≤ StopFilter.information P := by
  rw [h.information]
  exact sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (h.nonneg i 0)

theorem Smooth.score_product (h : Smooth P) (Y : Ω → ℝ) :
    (∑ i, Y i * deriv (P i) 0) ^ 2 ≤
      (∑ i, Y i ^ 2 * P i 0) * StopFilter.information P := by
  rw [h.information]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (sq_nonneg _) (h.nonneg i 0))
    (fun i _ => div_nonneg (sq_nonneg _) (h.nonneg i 0)) (fun i _ => ?_)
  by_cases hz : P i 0 = 0
  · simp [hz,h.null i hz]
  exact le_of_eq (by field_simp)

def mean (Y : Ω → ℝ) (P : Ω → ℝ → ℝ) (t : ℝ) := ∑ i, Y i * P i t

def variance (Y : Ω → ℝ) (P : Ω → ℝ → ℝ) :=
  ∑ i, (Y i - mean Y P 0)^2 * P i 0

theorem Smooth.mean_deriv (h : Smooth P) (Y : Ω → ℝ) :
    HasDerivAt (mean Y P) (∑ i, Y i * deriv (P i) 0) 0 :=
  HasDerivAt.fun_sum fun i _ => (h.diff i).hasDerivAt.const_mul _

theorem Smooth.calibration (h : Smooth P) (hn : ∀ t, ∑ y, P y t = 1) (Y : Ω → ℝ) :
    deriv (mean Y P) 0 ^ 2 ≤ variance Y P * StopFilter.information P := by
  have hd := HasDerivAt.fun_sum (u := univ) fun i _ => (h.diff i).hasDerivAt
  rw [show (fun t => ∑ i, P i t) = fun _ => 1 from funext hn] at hd
  have hz := hd.unique (hasDerivAt_const 0 _)
  have hb := h.score_product (fun i => Y i - mean Y P 0)
  rw [(h.mean_deriv Y).deriv,variance]
  simpa only [sub_mul,sum_sub_distrib,← Finset.mul_sum,hz,mul_zero,sub_zero] using hb

variable {R : ι → Ω → ℝ → ℝ}

def merge (R : ι → Ω → ℝ → ℝ) (y : Ω) (t : ℝ) := ∑ i, R i y t

omit [Fintype Ω] in
theorem merge_deriv (h : ∀ i, Smooth (R i)) (y : Ω) :
    HasDerivAt (merge R y) (∑ i, deriv (R i y) 0) 0 :=
  HasDerivAt.fun_sum fun i _ => ((h i).diff y).hasDerivAt

omit [Fintype Ω] in
theorem merge_smooth (h : ∀ i, Smooth (R i)) : Smooth (merge R) :=
  ⟨fun y t => sum_nonneg fun i _ => (h i).nonneg y t,
    fun y => (merge_deriv h y).differentiableAt⟩

theorem merge_information (h : ∀ i, Smooth (R i)) :
    StopFilter.information (merge R) ≤ ∑ i, StopFilter.information (R i) := by
  simp only [(merge_smooth h).information,fun i => (h i).information]
  rw [sum_comm (s := univ) (t := univ) (f := fun i y => deriv (R i y) 0 ^ 2 / R i y 0)]
  refine sum_le_sum fun y _ => ?_
  rw [(merge_deriv h y).deriv]
  rcases ((merge_smooth h).nonneg y 0).eq_or_lt with he | hp
  · rw [← he,div_zero]
    exact sum_nonneg fun i _ => div_nonneg (sq_nonneg _) ((h i).nonneg y 0)
  rw [div_le_iff₀' hp,merge]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => (h i).nonneg y 0)
    (fun i _ => div_nonneg (sq_nonneg _) ((h i).nonneg y 0)) (fun i _ => ?_)
  by_cases hz : R i y 0 = 0
  · simp [hz,(h i).null y hz]
  exact le_of_eq (by field_simp)

#print axioms Smooth.null
#print axioms Smooth.score_product
#print axioms Smooth.calibration
#print axioms merge_smooth
#print axioms merge_information

end QuantumLearning.StopBridge
