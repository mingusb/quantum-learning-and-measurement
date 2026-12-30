import KerrCrossing

/-!
# The outer horizon, the forward generator condition and the proper-time bound
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def horizon (a : ℝ) := 1 + Real.sqrt (1-a^2)
def limitTime (a R : ℝ) := 8/3 * (R*Real.sqrt R - horizon a*Real.sqrt (horizon a))

theorem horizon_bounds (a : ℝ) : horizon a ∈ Icc 1 2 := by
  have h : Real.sqrt (1-a^2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith [sq_nonneg a]
  unfold horizon
  constructor <;> linarith [Real.sqrt_nonneg (1-a^2)]

theorem horizon_root {a : ℝ} (ha : a^2 ≤ 1) :
    (horizon a)^2-2*horizon a+a^2 = 0 := by
  unfold horizon
  linarith only [Real.sq_sqrt (sub_nonneg.mpr ha)]

/-- Physical inputs to the sufficient condition in the paper. -/
structure Permit (a R e l q : ℝ) : Prop where
  spin : a^2 ≤ 1
  start : 2 < R
  positive : 0 < e
  energy : 1-1/(2*R) ≤ e^2
  carter : 0 ≤ q
  angle : l^2+q ≤ 1

variable {a R e l q : ℝ}

theorem future_generator (h : Permit a R e l q) :
    0 < e-a*l/(2*horizon a) := by
  have hR := h.start
  have hB := (horizon_bounds a).1
  have ha := h.spin
  have hl : l^2 ≤ 1 := by linarith only [h.angle,h.carter]
  have hal : a*l ≤ 1 := by nlinarith [sq_nonneg (a-l)]
  have hb : 1/(2*R) ≤ 1/4 := by
    rw [div_le_iff₀ (by linarith : 0 < 2*R)]
    linarith
  have he : 1/2 < e := by nlinarith only [h.positive,h.energy,hb]
  have hu : a*l/(2*horizon a) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith : 0 < 2*horizon a)]
    linarith
  linarith

theorem no_zero (h : Permit a R e l q) {r : ℝ} (hr : r ∈ Icc (horizon a) R) :
    0 < radial a e l q r := by
  have h₁ := (horizon_bounds a).1.trans hr.1
  have h₂ : 0 < r := by linarith
  exact lt_of_lt_of_le (by positivity)
    (capture_margin h.spin h.start.le h₁ hr.2 h.energy h.carter h.angle)

theorem time_pos (h : 2 < R) (a : ℝ) : 0 < limitTime a R := by
  have hb := horizon_bounds a
  have ht := hb.2.trans_lt h
  have hh : 0 < horizon a := lt_of_lt_of_le zero_lt_one hb.1
  unfold limitTime
  apply mul_pos (by norm_num)
  apply sub_pos.mpr
  exact (mul_lt_mul_of_pos_right ht (Real.sqrt_pos.mpr hh)).trans_le
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.le) (hh.trans ht).le)

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.horizon_bounds
#print axioms QuantumLearning.Tidal.Flow.horizon_root
#print axioms QuantumLearning.Tidal.Flow.future_generator
#print axioms QuantumLearning.Tidal.Flow.no_zero
#print axioms QuantumLearning.Tidal.Flow.time_pos

