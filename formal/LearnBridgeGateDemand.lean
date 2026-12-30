import LearnBridgeGateCosts

/-!
# Reduction of the expected screening cost to two deterministic terms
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

variable [Nonempty ι]

theorem demand_le (T : Tuning M G) (hp : Moment P s) (hd : Cover s δ J)
    (hj : Project.Strong s (2*j)) (hℓ : ℓ ≤ J)
    (hb : Valid B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ) N steps) :
    demand B T P s (Project.quota s δ J ℓ) ℓ steps ≤
      headCost T ι s j * (12 * size ℓ +
        ceiling (extent ℓ)^2 * surplus s (Project.quota s δ J ℓ) ℓ) := by
  have hl := hb.trim.adapt
  have hc : 0 ≤ headCost T ι s j := by linarith [headCost_ge (ι := ι) T P.nonneg s j]
  have hu := surplus_nn s hb.accuracy ℓ
  have hz := size_pos ℓ
  have he (i : Fin L) :
      rung (extent ℓ) L i.succ.val *
        population B T P s (Project.quota s δ J ℓ) ℓ steps i.succ.val ≤
        headCost T ι s j * ((Real.exp (-rung (extent ℓ) L i.val) *
          rung (extent ℓ) L i.succ.val) * size ℓ +
          rung (extent ℓ) L i.succ.val * surplus s (Project.quota s δ J ℓ) ℓ) := by
    have hr : 0 ≤ rung (extent ℓ) L i.succ.val := by linarith [hl.minimum i.succ.val]
    refine (mul_le_mul_of_nonneg_left (count T hp hd hj hℓ hb i.castSucc) hr).trans_eq ?_
    simp only [Fin.val_succ,Fin.val_castSucc]
    ring
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ?_ hz.le)
    (mul_le_mul_of_nonneg_right hl.sum_after hu)) hc
  simpa only [← Fin.sum_univ_eq_sum_range,Fin.val_succ] using hl.series

def labor (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  8 + 12 * headCost T ι s j

theorem labor_nn (T : Tuning M G) (hm : 0 ≤ M) (s : ℝ) (j : ℕ) :
    0 ≤ labor T ι s j := by unfold labor; linarith [headCost_ge (ι:=ι) T hm s j]

theorem adjusted_demand (T : Tuning M G) (hp : Moment P s) (hd : Cover s δ J)
    (hj : Project.Strong s (2*j)) (hℓ : ℓ ≤ J)
    (hb : Valid B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ) N steps) :
    Fintype.card (Project.Index ℓ) * 4 + demand B T P s (Project.quota s δ J ℓ) ℓ steps ≤
      labor T ι s j * (size ℓ +
        ceiling (extent ℓ)^2 * surplus s (Project.quota s δ J ℓ) ℓ) := by
  have hc : 0 ≤ headCost T ι s j := by linarith [headCost_ge (ι := ι) T P.nonneg s j]
  have hu := mul_nonneg (sq_nonneg (ceiling (extent ℓ))) (surplus_nn s hb.accuracy ℓ)
  unfold labor
  linarith [mul_nonneg hc hu,demand_le T hp hd hj hℓ hb,count_le ℓ]

#print axioms demand_le
#print axioms adjusted_demand

end Gate
end Dark
end QuantumLearning.Stationary
