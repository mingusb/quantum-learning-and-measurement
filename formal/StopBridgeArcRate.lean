import StopBridgeArcPathPrice
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace Arc
variable {u v s α k : ℝ}

def rate (ε : ℝ) := log (1 / (1-ε^2))

def cost (ε η : ℝ) := 1 + log (1/η) / rate ε

theorem endpoint (η : ℝ) : cost 1 η = 1 := by simp [cost,rate]

theorem positive (he : 1/2 < ε) (he' : ε < 1) : 0 < 1 - ε^2 := by
  nlinarith

theorem floor (he : 1/2 < ε) (he' : ε < 1) : 1/4 ≤ rate ε := by
  have hh := log_le_sub_one_of_pos (positive he he')
  rw [rate,one_div (1-ε^2),log_inv]
  nlinarith

theorem sqrt_bounds (he : 0 ≤ ε) (he' : ε < 1) :
    2 * √(1-ε^2) ≤ width ε ∧ width ε ≤ π * √(1-ε^2) := by
  rw [width,← sin_arccos]
  refine ⟨mul_le_mul_of_nonneg_left (sin_le (arccos_nonneg ε)) (by norm_num),?_⟩
  have hl := mul_le_sin (arccos_pos.mpr he').le (arccos_le_pi_div_two.mpr he)
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hl
  linarith

theorem scale_bound (he : 1/2 < ε) (he' : ε < 1) :
    scale (width ε) ≤ 30 * rate ε := by
  have hp := positive he he'
  have hz := sqrt_pos_of_pos hp
  have hh := log_le_log (mul_pos (by norm_num : (0:ℝ)<2) hz)
    (sqrt_bounds (by linarith) he').1
  rw [log_mul (by norm_num) hz.ne',log_sqrt hp.le] at hh
  have hm := log_le_sub_one_of_pos (show 0 < 3*π/2 by positivity)
  rw [log_div (by positivity) (by norm_num)] at hm
  have hf := floor he he'
  rw [scale,log_div (by positivity) (width_pos he').ne',rate,one_div (1-ε^2),log_inv]
  rw [rate,one_div (1-ε^2),log_inv] at hf
  linarith [pi_lt_four]

theorem scale_lower (he : 1/2 < ε) (he' : ε < 1) :
    rate ε / 2 ≤ log (2*π*exp 1 / width ε) := by
  have hp := positive he he'
  have hz := sqrt_pos_of_pos hp
  have hh := log_le_log (width_pos he') (sqrt_bounds (by linarith) he').2
  rw [log_mul pi_pos.ne' hz.ne',log_sqrt hp.le] at hh
  rw [rate,one_div (1-ε^2),log_inv,log_div (by positivity) (width_pos he').ne',
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by norm_num) pi_pos.ne']
  linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem interpolation_le (ha : 0 < α) :
    log (2*π*exp 1 / α) ≤ scale α := by
  rw [scale,log_div (by positivity) ha.ne',log_div (by positivity) ha.ne',
    log_mul (by positivity) (exp_pos _).ne',log_exp]
  have hh := log_le_log (by positivity) (by linarith [pi_pos] : 2*π ≤ 3*π)
  linarith

#print axioms endpoint
#print axioms scale_bound
#print axioms scale_lower
#print axioms interpolation_le
end Arc
end Phase.Certification.Integrated
