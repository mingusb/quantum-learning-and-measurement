import LearnBridgeGateProbability

/-!
# Expected number retained after any prescribed stage
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0:ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}
variable {steps : Fin (L+1) → ℕ}

def population (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s t : ℝ) (ℓ : ℕ) (steps : Fin (L+1) → ℕ) (i : ℕ) :=
  ∑ a : Project.Index ℓ, probability B T P s t a steps i

theorem population_le (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s t : ℝ) (ℓ : ℕ) (steps : Fin (L+1) → ℕ) (i : ℕ) :
    population B T P s t ℓ steps i ≤ 2 * size ℓ := by
  refine (sum_le_sum fun a _ => (probability_unit B T P s t a steps i).2).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact count_le _

def surplus (s t : ℝ) (ℓ : ℕ) := min (size ℓ) ((1/dyad ℓ s)/t + 1)

def headCost (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  2 + keepFactor ι * (2 + Project.residualCost ι M s) + Project.bandCost T ι s j

theorem surplus_nn (s : ℝ) (ht : 0 < t) (ℓ : ℕ) : 0 ≤ surplus s t ℓ := by
  have := dyad_pos ℓ s
  exact le_min (size_pos ℓ).le (by positivity)

variable [Nonempty ι]

theorem bandCost_nn (T : Tuning M G) (hm : 0 ≤ M) (s : ℝ) (j : ℕ) :
    0 ≤ Project.bandCost T ι s j := by
  have := Project.projectionCost_nn (ι := ι) T hm s j
  unfold Project.bandCost
  positivity

theorem headCost_ge (T : Tuning M G) (hm : 0 ≤ M) (s : ℝ) (j : ℕ) :
    2 ≤ headCost T ι s j := by
  have := Project.residualCost_nn ι hm s
  have := bandCost_nn (ι := ι) T hm s j
  have := keepFactor_one ι
  unfold headCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem population_raw (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (hj : Project.Strong s (2*j)) (hℓ : ℓ ≤ J)
    (hb : Valid B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ) N steps)
    (i : Fin (L+1)) :
    population B T P s (Project.quota s δ J ℓ) ℓ steps (i.val+1) ≤
      keepFactor ι * (2 * size ℓ * Real.exp (-rung (extent ℓ) L i.val) +
        (Project.residualCost ι M s / dyad ℓ s) / Project.quota s δ J ℓ) +
        Project.bandCost T ι s j := by
  have ht := hb.accuracy
  refine (sum_le_sum fun a _ => likelihood T hp hb a j i).trans ?_
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sum_div]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (count_le _) (Real.exp_pos _).le)
      (div_le_div_of_nonneg_right (Project.leak hp hd.positive ℓ) ht.le))
    (zero_le_one.trans (keepFactor_one ι))) ?_
  exact (div_le_iff₀ (pow_pos ht _)).mpr (Project.risk_band B T hp hd hj hℓ)

#print axioms population_raw

end Gate
end Dark
end QuantumLearning.Stationary
