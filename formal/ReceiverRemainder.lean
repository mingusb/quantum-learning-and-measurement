import ReceiverChoice

/-!
# The change in strength settings contributes no first-order error
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase Filter Topology Asymptotics

def movement (w v : Fit) :=
  ∑ i : Step, 12 * |efficiency (choiceAt v) i - efficiency (choiceAt w) i|

theorem choice_expansion (w v : Fit) :
    fullSlope v - atSettings (choiceAt w) v ≤
      ∑ i, (demand v i - demand w i) *
        (efficiency (choiceAt v) i - efficiency (choiceAt w) i) := by
  have hs : atSettings (choiceAt v) w ≤ atSettings (choiceAt w) w :=
    (response_le_full _ (choice_spec v).1).trans_eq (choice_spec w).2.symm
  have h0 : fullSlope v = atSettings (choiceAt v) v := (choice_spec v).2.symm
  rw [h0]
  have he : atSettings (choiceAt v) v - atSettings (choiceAt w) v -
      (atSettings (choiceAt v) w - atSettings (choiceAt w) w) =
      ∑ i, (demand v i - demand w i) *
        (efficiency (choiceAt v) i - efficiency (choiceAt w) i) := by
    simp only [sum_efficiency,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← he]
  linarith only [hs]

theorem movement_bound (w v : Fit) :
    ‖fullSlope v - atSettings (choiceAt w) v‖ ≤ movement w v * ‖v-w‖ := by
  have h : atSettings (choiceAt w) v ≤ fullSlope v := response_le_full _ (choice_spec w).1
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),movement,Finset.sum_mul]
  apply (choice_expansion w v).trans
  apply Finset.sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (demand_change w v i) (abs_nonneg _)).trans
  exact le_of_eq (by ring)

theorem movement_limit {w : Fit} (hw : Window protectedFit.center protectedRadius w) :
    Tendsto (movement w) (𝓝 w) (𝓝 0) := by
  let G := fun b => ∑ i : Step, 12 * |efficiency b i - efficiency (choiceAt w) i|
  have gc : Continuous G :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((efficiency_continuous i).sub continuous_const).abs)
  have hz : G (choiceAt w) = 0 := by simp [G]
  have ht := (gc.tendsto (choiceAt w)).comp (choice_continuous hw).tendsto
  rw [hz] at ht
  exact ht

theorem small_change {w : Fit} {f g : Fit → ℝ} (h : Tendsto g (𝓝 w) (𝓝 0))
    (hh : ∀ v, ‖f v‖ ≤ g v * ‖v-w‖) : f =o[𝓝 w] fun v => v - w := by
  refine IsLittleO.of_bound fun c hc => ?_
  have he : ∀ᶠ v in 𝓝 w, g v < c := h.eventually (gt_mem_nhds hc)
  exact he.mono fun v hv => (hh v).trans (mul_le_mul_of_nonneg_right hv.le (norm_nonneg _))

theorem fixed_remainder {w : Fit} (hw : Window protectedFit.center protectedRadius w) :
    (fun v => fullSlope v - atSettings (choiceAt w) v) =o[𝓝 w] fun v => v - w :=
  small_change (movement_limit hw) (movement_bound w)

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.choice_expansion
#print axioms QuantumLearning.Receiver.movement_bound
#print axioms QuantumLearning.Receiver.movement_limit
#print axioms QuantumLearning.Receiver.small_change
#print axioms QuantumLearning.Receiver.fixed_remainder

