import StopBridgeBernoulli
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X : Type} [Fintype X] {L : X → ℝ → ℝ≥0∞} {k c ε η ρ : ℝ}

theorem radius_pos (he : 0 < η) (he' : η ≤ 1/2) : 0 < radius η := by
  have hh : 0 < 1-η := by linarith
  unfold radius
  positivity

theorem radius_pow (he : 0 < η) (he' : η ≤ 1/3) : (radius η)^32 ≤ η := by
  have hh : 0 < 1-η := by linarith
  have hr : (radius η)^2 = 4 * η * (1-η) := by
    rw [radius,mul_pow,mul_pow,sq_sqrt he.le,sq_sqrt hh.le]
    ring
  have hu : (radius η)^2 ≤ 8/9 := by
    nlinarith only [hr,mul_nonneg (show 0 ≤ 1/3-η by linarith) (show 0 ≤ 2/3-η by linarith)]
  have hw : ((radius η)^2)^15 ≤ 1/4 :=
    (pow_le_pow_left₀ (sq_nonneg _) hu 15).trans (by norm_num)
  rw [show 32 = 2*15 + 2 by norm_num,pow_add,pow_mul]
  exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans (by nlinarith)

theorem radius_log (he : 0 < η) (he' : η ≤ 1/3) :
    log (1/η) ≤ 32 * log (1/radius η) := by
  have hr := radius_pos he (by linarith)
  have h := log_le_log (pow_pos hr 32) (radius_pow he he')
  rw [log_pow] at h
  rw [one_div,one_div,log_inv,log_inv]
  norm_num at h
  linarith

theorem perfect_log (he : 0 ≤ η) : log (1/η) = 2 * log (1/√η) := by
  rw [one_div,one_div,log_inv,log_inv,log_sqrt he]
  ring

theorem arc_factor (he : 0 < ε) (he' : ε ≤ 1/2) :
    1 / (6 * π * ε) ≤ √(1-ε^2) / (π*ε) := by
  have hp : (1/2:ℝ) ≤ √(1-ε^2) := (le_sqrt (by norm_num) (by nlinarith)).mpr (by nlinarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ π*ε by positivity),
    show 0 ≤ π*ε by positivity]

theorem cyclic_factor (he : 1/2 ≤ ε) : 1 / (6 * π * ε) ≤ 1/(3 * π) := by
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right he pi_pos.le]

#print axioms radius_pow
#print axioms radius_log
#print axioms perfect_log
#print axioms arc_factor
end Phase.Certification.Integrated
