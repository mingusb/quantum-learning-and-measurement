import ReceiverDecisionChord

/-!
# The whole path of a detector bounds the angle between its endpoint laws
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


open InnerProductGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {U : E → H}

structure UnitResponse (U : E → H) : Prop where
  unit : ∀ x, ‖U x‖ = 1
  chord : ∀ x y, ‖U x-U y‖ ≤ ‖x-y‖

theorem steps (h : UnitResponse U) (x v : E) (n : ℕ) :
    angle (U x) (U (x + (n:ℝ) • v)) ≤ n*(‖v‖ + π/2 * ‖v‖^2) := by
  induction n with
  | zero =>
    have hu : U x ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; norm_num)
    simp [angle_self hu]
  | succ n ih =>
    let z := x + (n:ℝ) • v
    have he : ‖U z - U (z+v)‖ ≤ ‖v‖ := by
      simpa using h.chord z (z+v)
    have hl : angle (U z) (U (z+v)) ≤ ‖v‖ + π/2 * ‖v‖^2 :=
      (angle_chord (h.unit _) (h.unit _)).trans
        (add_le_add he (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (norm_nonneg _) he 2) (by positivity)))
    rw [Nat.cast_add_one,add_smul,one_smul,← add_assoc,add_mul,one_mul]
    exact (angle_le_angle_add_angle _ (U z) _).trans (add_le_add ih hl)

theorem small_steps (h : UnitResponse U) (x y : E) {n : ℕ} (hn : 0 < n) :
    angle (U x) (U y) ≤ ‖x-y‖ + (π/2 * ‖x-y‖^2)/n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hi := steps h x ((n:ℝ)⁻¹ • (y-x)) n
  rw [smul_inv_smul₀ hp.ne',add_sub_cancel,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),norm_sub_rev] at hi
  apply hi.trans_eq
  field_simp

theorem angle_bound (h : UnitResponse U) (x y : E) :
    angle (U x) (U y) ≤ ‖x-y‖ := by
  by_contra! ha
  have hpos := sub_pos.mpr ha
  obtain ⟨n,hn⟩ := exists_nat_gt ((π/2 * ‖x-y‖^2)/(angle (U x) (U y) - ‖x-y‖))
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hl := small_steps h x y (Nat.cast_pos.mp hp)
  have hk := div_lt_iff₀ hpos |>.mp hn
  have ht : (π/2 * ‖x-y‖^2)/n < angle (U x) (U y) - ‖x-y‖ := by
    rw [div_lt_iff₀ hp,mul_comm _ (n:ℝ)]
    exact hk
  linarith only [hl,ht]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.steps
#print axioms QuantumLearning.Receiver.Decision.small_steps
#print axioms QuantumLearning.Receiver.Decision.angle_bound

