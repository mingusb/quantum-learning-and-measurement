import ReceiverLimitLift
import ReceiverLimitCost

/-!
# The optimal final sign has strictly positive precision throughout both sets of errors
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem point_effort :
    (points.map Pulse.entry).all (fun e => decide (e.effort ≤ unitScale^2)) = true := by
  decide +kernel

theorem nominal_sign : Settings template (fun d => (Nsig:ℝ) / axisScale * d.signal) := by
  have hs : (points.map Pulse.entry).map Entry.input = template := by
    simpa only [List.map_map,Function.comp_def,Pulse.entry] using! point_old
  have ht : ∀ e ∈ points.map Pulse.entry, (e.effort:ℝ) ≤ axisScale^2 := by
    intro e he
    have hh : e.effort ≤ unitScale^2 := of_decide_eq_true (List.all_eq_true.mp point_effort e he)
    unfold axisScale
    exact_mod_cast hh
  have hu := block_settings axisScale_pos ht
  rw [hs] at hu
  convert hu using 1
  funext d
  rw [centered_rate point_centered]
  ring

theorem floor_slope : 1/1000 * reference < (Nsig:ℝ) / axisScale := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left scale_bounds.2
    (by norm_num : (0:ℝ) ≤ 1/1000))
  norm_num [highScale,Nsig,axisScale,unitScale]

theorem positive_best {ys : List Sample} {δ : ℝ}
    (q : Fit) (hd : δ ≤ 1/1000)
    (hn : old ys = template) (he : permitted (allowance δ) ys) :
    0 < best (Survey arbitrary q [ys]) singleTiming.fit := by
  have hs := nominal_sign
  rw [← hn] at hs
  obtain ⟨e,hb,hy⟩ := adjustment hs he q
  have hl := total_length hn
  rw [hl] at hb
  have ha : 0 < (Nsig:ℝ)/axisScale+e := by
    rw [abs_le,allowance] at hb
    norm_num only [Nat.cast_ofNat] at hb
    linarith only [hb.1,mul_le_mul_of_nonneg_right hd reference_pos.le,floor_slope]
  have ht := mul_pos (transmission_pos he) ha
  apply lt_of_lt_of_le (pow_pos ht 2)
  refine readout_le_best (List.ne_nil_of_length_pos (by rw [hl]; decide)) hy he ?_ ht
  intro d
  simp only [shift]
  ring

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.point_effort
#print axioms QuantumLearning.Receiver.Robust.nominal_sign
#print axioms QuantumLearning.Receiver.Robust.floor_slope
#print axioms QuantumLearning.Receiver.Robust.positive_best

