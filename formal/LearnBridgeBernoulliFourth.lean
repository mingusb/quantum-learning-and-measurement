import LearnBridgeFourthIdentity

/-!
# Rare-event fourth moment of an empirical binary probability
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Samples
open Calibration ProductTest
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k m : ℕ}

def fourth (q m : ℝ) := q^2/m^2 + q/m^3

theorem fourth_nonneg {q m : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) : 0 ≤ fourth q m := by
  unfold fourth
  positivity

theorem fourth_mono {q r m : ℝ} (hq : 0 ≤ q) (h : q ≤ r) (hm : 0 ≤ m) :
    fourth q m ≤ fourth r m := by
  unfold fourth
  gcongr

def residual (p : Set.Icc (0:ℝ) 1) (y : Bool) := digit y - p.val

theorem residual_abs (p : Set.Icc (0:ℝ) 1) (y : Bool) : |residual p y| ≤ 1 := by
  have hp := p.property
  cases y <;> simp [residual,digit] <;> rw [abs_le] <;> constructor <;> linarith [hp.1,hp.2]

theorem residual_two (p : Set.Icc (0:ℝ) 1) :
    moment (coin p) (residual p) 2 = p.val - p.val ^ 2 := by
  simp [moment,Law.avg,coin,residual,digit]
  ring

theorem residual_four (p : Set.Icc (0:ℝ) 1) :
    moment (coin p) (residual p) 4 ≤ p.val := by
  refine le_trans (b := moment (coin p) (residual p) 2) ?_ ?_
  · refine Law.mono _ fun y => ?_
    rw [show 4 = 2 + 2 from rfl,pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (residual_abs _ _))
  rw [residual_two]
  exact sub_le_self _ (sq_nonneg _)

theorem total_four (p : Set.Icc (0:ℝ) 1) (k : ℕ) :
    moment (iid (coin p) k) (total (residual p)) 4 ≤
      (k:ℝ) * p.val + 3 * k^2 * p.val^2 := by
  have hh : (coin p).avg (residual p) = 0 := coin_mean _
  rw [moment_four hh]
  refine add_le_add (mul_le_mul_of_nonneg_left (residual_four p) (by positivity)) ?_
  have h : moment (coin p) (residual p) 2 ≤ p.val :=
    (residual_two p).le.trans (sub_le_self _ (sq_nonneg _))
  refine mul_le_mul ?_ (pow_le_pow_left₀ (moment_nonneg _ _ (by decide)) h _) (sq_nonneg _)
    (by positivity)
  nlinarith

theorem frequency_four (p : Set.Icc (0:ℝ) 1) (hk : 0 < k) :
    (iid (coin p) k).avg (fun w => |frequency w - p.val|^4) ≤ 3 * fourth p.val k := by
  have hk' : 0 < (k:ℝ) := by positivity
  have he (w : Fin k → Bool) : |frequency w - p.val|^4 =
      total (residual p) w ^ 4 * ((k:ℝ)⁻¹)^4 := by
    rw [Even.pow_abs (by decide : Even 4)]
    simp only [frequency,total,residual,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  simp_rw [he,Law.right]
  refine (mul_le_mul_of_nonneg_right (total_four p k) (by positivity : 0 ≤ ((k:ℝ)⁻¹)^4)).trans ?_
  unfold fourth
  have hp := p.property.1
  field_simp
  nlinarith

#print axioms total_four
#print axioms frequency_four

end Samples
end QuantumLearning.Stationary
