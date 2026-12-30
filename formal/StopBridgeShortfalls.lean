import StopBridgeHinge
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


def timeGap (m : ℕ) (s : State) : ℝ := (m:ℝ) / 2 - s.time + 2*s.left

def costGap (m : ℕ) (s : State) : ℝ := (s.reserve:ℝ) + allowance m - drift m * s.left

def timeRisk (m : ℕ) (s : State) :=
  monitor ((m:ℝ)/4) (2 * Real.log m) (timeGap m s) s.left

def costRisk (m : ℕ) (s : State) :=
  monitor (allowance m) (allowance m) (costGap m s) s.left

variable {s : State}

lemma timeRisk_nonneg (m : ℕ) (s : State) : 0 ≤ timeRisk m s :=
  monitor_nonneg (mul_nonneg (by norm_num) (log_nat_nonneg _)) _ _ _

lemma costRisk_nonneg (m : ℕ) (s : State) : 0 ≤ costRisk m s :=
  monitor_nonneg (Nat.cast_nonneg _) _ _ _

lemma timeRisk_high (h : Large m) (hb : s.reserve ≤ allowance m) (ht : s.time < s.reserve.sqrt) :
    1 ≤ timeRisk m s := by
  apply monitor_high (div_pos h.real_pos (by norm_num))
    (mul_nonneg (by norm_num) h.log_pos.le)
  rw [timeGap]
  linarith [Nat.cast_lt (α:=ℝ) |>.mpr ht,h.length_bound hb,Nat.cast_nonneg (α:=ℝ) s.left,h.real_pos]

lemma costRisk_high (h : Large m) (hk : s.left = 0) : 1 ≤ costRisk m s := by
  apply monitor_high h.allowance_pos (Nat.cast_nonneg _)
  simp [costGap,hk]

lemma timeGap_advance (ha : s.active m) (hi : i ∈ durations s.reserve.sqrt) :
    timeGap m (s.advance i) = timeGap m s + ((i:ℝ) - 2) := by
  have ht := (durations_iff.mp hi).2.trans ha.2.2
  simp only [timeGap,State.advance,Nat.cast_sub ht,Nat.cast_sub ha.1,Nat.cast_one]
  ring

lemma costGap_advance (ha : s.active m) (hi : i ∈ durations s.reserve.sqrt) :
    costGap m (s.advance i) = costGap m s + (drift m - (charge i:ℝ)) := by
  simp only [costGap,State.advance,Nat.cast_sub (charge_allowed hi),Nat.cast_sub ha.1,Nat.cast_one]
  ring

lemma timeRisk_step (h : Large m) (hb : s.reserve ≤ allowance m) (ha : s.active m) :
    E s.reserve.sqrt (fun i => timeRisk m (s.advance i)) ≤ timeRisk m s := by
  have hl := Nat.sqrt_pos.mpr (h.positive.trans ha.2.1)
  have hg : E s.reserve.sqrt (fun i => (i:ℝ) - 2) ≤ 0 := by
    rw [E_sub,E_const hl]
    linarith [E_mean s.reserve.sqrt]
  refine le_trans ?_ (E_monitor hl ha.1 hg (time_second h.log_eight hl (h.length_nat hb)) _ _)
  apply (E_congr _).le
  intro i hi
  rw [timeRisk,timeGap_advance ha hi]
  rfl

lemma costRisk_step (h : Large m) (hb : s.reserve ≤ allowance m) (ha : s.active m) :
    E s.reserve.sqrt (fun i => costRisk m (s.advance i)) ≤ costRisk m s := by
  have hl := Nat.sqrt_pos.mpr (h.positive.trans ha.2.1)
  have hg : E s.reserve.sqrt (fun i => drift m - (charge i:ℝ)) ≤ 0 := by
    rw [E_sub,E_const hl]
    exact sub_nonpos.mpr (charge_lower h.positive ha.2.1)
  have hs := (drift_second h.positive h.log_eight ha.2.1).trans (Nat.cast_le.mpr hb)
  refine le_trans ?_ (E_monitor hl ha.1 hg hs _ _)
  apply (E_congr _).le
  intro i hi
  rw [costRisk,costGap_advance ha hi]
  rfl

#print axioms timeRisk_step
#print axioms costRisk_step
end Budget
end QuantumLearning.StopBridge.Prices
