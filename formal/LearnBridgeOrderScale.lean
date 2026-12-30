import LearnBridgeRateLimit

/-!
# Choosing the truncation order for the inverse modulus
-/

open Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

variable {x B C δ : ℝ} {N : ℕ}

def orderScale (x : ℝ) := Real.sqrt (x / Real.log x)
def decayScale (x : ℝ) := Real.sqrt (x * Real.log x)
def tailScale (x : ℝ) := Real.sqrt (Real.sqrt x)

theorem orderScale_pos (hx : 1 < x) : 0 < orderScale x :=
  Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans hx) (Real.log_pos hx))

theorem decayScale_pos (hx : 1 < x) : 0 < decayScale x :=
  Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans hx) (Real.log_pos hx))

theorem order_mul_log (hx : 1 < x) : orderScale x * Real.log x = decayScale x := by
  have h := (zero_lt_one.trans hx).le
  have hl := Real.log_pos hx
  rw [orderScale, decayScale, Real.sqrt_div h, Real.sqrt_mul h]
  field_simp
  rw [Real.sq_sqrt hl.le]

theorem order_mul_decay (hx : 1 < x) : orderScale x * decayScale x = x := by
  rw [← order_mul_log hx, ← mul_assoc, ← sq, orderScale,
    Real.sq_sqrt (div_pos (zero_lt_one.trans hx) (Real.log_pos hx)).le,
    div_mul_cancel₀ _ (Real.log_pos hx).ne']

theorem tail_log (hx : 0 ≤ x) : Real.log (tailScale x) = Real.log x / 4 := by
  rw [tailScale, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx]
  ring

theorem decay_lower (hx : 0 ≤ x) (hl : 1 ≤ Real.log x) :
    Real.sqrt x ≤ decayScale x := by
  unfold decayScale
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hx hl)

theorem order_lower (hx : 1 < x) (hs : 512 ≤ Real.sqrt x) :
    16 ≤ orderScale x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (zero_lt_one.trans hx))
  rw [Real.log_sqrt (zero_lt_one.trans hx).le] at h
  have hp := Real.log_pos hx
  rw [orderScale, Real.le_sqrt (by norm_num) (div_pos (zero_lt_one.trans hx) hp).le,
    le_div_iff₀ hp]
  nlinarith only [h, Real.sq_sqrt (zero_lt_one.trans hx).le,
    mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)]

theorem L_tendsto : Tendsto L (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (1-b),
    self_mem_nhdsWithin] with δ h hδ
  rw [L_eq hδ]
  linarith

#print axioms order_lower
#print axioms L_tendsto

end QuantumLearning.Control
