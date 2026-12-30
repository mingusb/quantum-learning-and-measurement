import LearnBridgeProjSmooth

/-!
# Pointwise and total projection bounds for the observed matrix features
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

theorem project_norm (s : ℝ) (F : Index ℓ → Feature ι) (i : Index ℓ) :
    ‖project s F i‖ ≤ amplification s / size ℓ * ∑ a, ‖F a‖ := by
  rw [project,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (bound s i a) (norm_nonneg _)

theorem project_total (s : ℝ) (F : Index ℓ → Feature ι) :
    ∑ i, ‖project s F i‖ ≤ (4 * amplification s) * ∑ a, ‖F a‖ := by
  refine (sum_le_sum fun i _ => project_norm s F i).trans ?_
  have ha := amp_nn s
  have hb := size_pos ℓ
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card ℓ) (by positivity)).trans_eq ?_
  field_simp

def field (P : Spectrum ι M) (ℓ : ℕ) (a : Index ℓ) := target P a.val

theorem trace (hp : Moment P s) (hs : 0 < s) (ℓ : ℕ) :
    ∑ a : Index ℓ, P.both a.val ≤ 32 * M / dyad ℓ (Bands.order s) :=
  (subsum _ _ P.both_nonneg).trans (hp.group hs ℓ)

theorem field_norm (hp : Moment P s) (hs : 0 < s) (ℓ : ℕ) :
    ∑ a : Index ℓ, ‖field P ℓ a‖ ≤ 32 * M / dyad ℓ (Bands.order s) :=
  (sum_le_sum fun a _ => target_bound P a.val).trans (trace hp hs ℓ)

def height (s : ℝ) (ℓ : ℕ) := if 1 < s then 1 / size ℓ ^ 2 else 0

theorem height_nn (s : ℝ) (ℓ : ℕ) : 0 ≤ height s ℓ := by
  unfold height
  split <;> positivity

def smoothCost (ι : Type) [Fintype ι] (M s : ℝ) :=
  Original.dimension ι * (amplification s * (32*M))

theorem projected_field (hp : Moment P s) (a : Index ℓ) :
    Original.size (project s (field P ℓ) a) ≤ smoothCost ι M s * height s ℓ := by
  have ha := amp_nn s
  have hb := size_pos ℓ
  have hd : 0 ≤ Original.dimension ι := Real.sqrt_nonneg _
  have hm := P.nonneg
  refine (Original.size_upper _).trans ?_
  by_cases h : Active s ℓ
  · have ht := field_norm hp (zero_lt_one.trans h.1) ℓ
    rw [Bands.order,min_eq_right h.1.le,dyad_one] at ht
    refine (mul_le_mul_of_nonneg_left ((project_norm s _ _).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))) hd).trans_eq ?_
    rw [smoothCost,height,ite_eq_left h.1]
    field_simp
  rw [project_zero h,norm_zero,mul_zero,smoothCost]
  have := height_nn s ℓ
  positivity

#print axioms project_total
#print axioms projected_field

end Project
end Dark
end QuantumLearning.Stationary
