import StopBridgeExpectation
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


def charge (i : ℕ) := i^2 - i
def drift (m : ℕ) := Real.log m / 4 - 2

lemma charge_le (i : ℕ) : charge i ≤ i^2 := Nat.sub_le _ _

lemma charge_cast (i : ℕ) : (charge i:ℝ) = (i:ℝ)^2 - i := by
  rw [charge,Nat.cast_sub (Nat.le_self_pow (by decide) _),Nat.cast_pow]

lemma charge_allowed (hi : i ∈ durations b.sqrt) : charge i ≤ b :=
  (charge_le i).trans ((Nat.pow_le_pow_left (durations_iff.mp hi).2 2).trans (Nat.sqrt_le' b))

lemma charge_mean (L : ℕ) :
    E L (fun i => (charge i:ℝ)) = shifted L 0 - E L (fun i => (i:ℝ)) := by
  simp only [charge_cast,E_sub,E_second]

lemma charge_upper (L : ℕ) : E L (fun i => (charge i:ℝ)) ≤ shifted L 0 := by
  rw [charge_mean]
  apply sub_le_self
  unfold E
  exact sum_nonneg fun i hi => by
    have h := durations_iff.mp hi
    exact mul_nonneg ((mass_law (h.1.trans_le h.2) le_rfl).nonneg _ hi) (Nat.cast_nonneg i)

lemma charge_lower (hm : 0 < m) (hb : m < b) :
    drift m ≤ E b.sqrt (fun i => (charge i:ℝ)) := by
  rw [drift,charge_mean]
  have hh := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hb.le)
  linarith [shifted_floor_lower (hm.trans hb),E_mean b.sqrt]

lemma charge_second (b : ℕ) : E b.sqrt (fun i => (charge i:ℝ)^2) ≤ b := by
  refine le_trans ?_ ((E_fourth b.sqrt).trans (by exact_mod_cast Nat.sqrt_le' b))
  refine E_mono fun i _ => ?_
  have he : (charge i:ℝ) ≤ (i:ℝ)^2 := by exact_mod_cast charge_le i
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) he 2).trans_eq (by ring)

lemma E_square_sub (hL : 0 < L) (f : ℕ → ℝ) (r : ℝ) :
    E L (fun i => (r - f i)^2) = E L (fun i => f i ^ 2) - 2*r * E L f + r^2 := by
  have he (i : ℕ) : (r - f i)^2 = f i ^ 2 - 2*r*f i + r^2 := by ring
  simp only [he,E_add,E_sub,E_mul,E_const hL]

lemma drift_nonneg (hl : 8 ≤ Real.log m) : 0 ≤ drift m := by
  rw [drift]
  linarith

lemma drift_second (hm : 0 < m) (hl : 8 ≤ Real.log m) (hb : m < b) :
    E b.sqrt (fun i => (drift m - (charge i:ℝ))^2) ≤ b := by
  have he := charge_lower hm hb
  have hp := Nat.sqrt_pos.mpr (hm.trans hb)
  rw [E_square_sub hp]
  nlinarith [charge_second b,drift_nonneg hl]

lemma time_second (hl : 8 ≤ Real.log m) (hp : 0 < L) (hL : L ≤ m) :
    E L (fun i => ((i:ℝ) - 2)^2) ≤ 2 * Real.log m := by
  have hh : ∀ i ∈ durations L, ((i:ℝ)-2)^2 ≤ (i:ℝ)^2 + 4 := by
    intro i _
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  refine (E_mono hh).trans ?_
  rw [E_add,E_second,E_const hp]
  linarith [shifted_zero_upper L,Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hL)]

#print axioms charge_lower
#print axioms charge_second
#print axioms drift_second
#print axioms time_second
end Budget
end QuantumLearning.StopBridge.Prices
