import ResetBridgeRenewDeclaredPhase
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

theorem cost_difference (m R : ℕ) (L : Set (List ℕ)) :
    price m R L - declaredPrice m R L = (F m L - greatest L)/R := by
  unfold price declaredPrice
  ring

theorem gain_mono (hl : Schedules m L) (hr : 0 < R) (hs : R ≤ b) :
    price m b L - declaredPrice m b L ≤ price m R L - declaredPrice m R L := by
  rw [cost_difference,cost_difference]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (greatest_range hl).2)
    (by positivity) (Nat.cast_le.mpr hs)

theorem gain_price (hl : Schedules m L) (hm : 0 < m) (hr : 0 < R) :
    price m R L / declaredPrice m R L =
      1 + (F m L - greatest L)/(m*R + greatest L) := by
  have hd : 0 < declaredPrice m R L := (Nat.cast_pos.mpr hm).trans_le (price_order hl R).1
  have hg : 0 < greatest L := (Nat.cast_pos.mpr hm).trans_le (greatest_range hl).1
  unfold price declaredPrice
  field_simp
  ring

theorem gain_ratio_mono (hl : Schedules m L) (hm : 0 < m) (hr : 0 < R) (hs : R ≤ b) :
    price m b L / declaredPrice m b L ≤ price m R L / declaredPrice m R L := by
  rw [gain_price hl hm (hr.trans_le hs),gain_price hl hm hr]
  have hg : 0 < greatest L := (Nat.cast_pos.mpr hm).trans_le (greatest_range hl).1
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sub_nonneg.mpr (greatest_range hl).2)
    (by positivity) (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs)
      (Nat.cast_nonneg _)) le_rfl))

theorem sufficient_memory (hm : 0 < m) (hr : 0 < R) (hs : F m L / m ≤ R) :
    price m R L ≤ 2*m := by
  rw [div_le_iff₀ (by positivity),mul_comm] at hs
  rw [price,two_mul]
  exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr hs)

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.cost_difference
#print axioms QuantumLearning.Reset.Renewal.gain_mono
#print axioms QuantumLearning.Reset.Renewal.gain_price
#print axioms QuantumLearning.Reset.Renewal.gain_ratio_mono
#print axioms QuantumLearning.Reset.Renewal.sufficient_memory
