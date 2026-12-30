import ReceiverTangency
import ReceiverInfluence

/-!
# One protected sign attains the minimum with both backgrounds removed
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

def opposite (d : Direction) : Direction := ⟨-d.signal,-d.plus,-d.cross⟩

theorem reversed_rate (w : Fit) (d : Direction) (b : Step → ℝ) :
    signal (driveAt w (opposite d)) b = -signal (driveAt w d) b := by
  rw [signal,signal,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [driveAt,responseAt,Orientation.rate,Axis.rate,opposite]
  ring

variable {w : Fit} {b : Step → ℝ}

theorem nuisance_null (hw : Window protectedFit.center protectedRadius w)
    (hm : ∀ v, fullSlope w ≤ fullSlope v) (hb : Maximizes w b)
    {d : Direction} (hd : d.signal = 0) : signal (driveAt w d) b = 0 := by
  have hx : (opposite d).signal = 0 := by simp [opposite,hd]
  have hy := nonneg_rate hw hm hb hx
  rw [reversed_rate] at hy
  exact le_antisymm (neg_nonneg.mp hy) (nonneg_rate hw hm hb hd)

theorem full_response (hw : Window protectedFit.center protectedRadius w)
    (hm : ∀ v, fullSlope w ≤ fullSlope v) (hb : Maximizes w b) (d : Direction) :
    response (driveAt w d) (lossRatios exposureLoss) b = fullSlope w * d.signal := by
  have he : signal (driveAt w d) b = signal (demand w) b * d.signal +
      signal (driveAt w (remainderDir w d)) b := by
    rw [signal,signal,signal,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [driveAt,driveAt,demand,split_panel (exposures i) w d]
    ring
  rw [nuisance_null hw hm hb (d := remainderDir w d) rfl,add_zero] at he
  rw [← hb.2,response,response,he]
  ring

set_option maxRecDepth 6000 in
theorem Maximizes.positive (hb : Maximizes w b) (hw : Window protectedFit.center protectedRadius w) :
    0 < fullSlope w := by
  rw [← hb.2,response]
  refine div_pos ?_ (normalizer_pos ratios_pos b)
  unfold signal
  apply Finset.sum_pos
  · exact fun i _ => mul_pos (demand_pos hw i) ((hb.stationary hw) i).1
  · exact Finset.univ_nonempty

theorem protected_attained (hw : Window protectedFit.center protectedRadius w)
    (hm : ∀ v, fullSlope w ≤ fullSlope v) : Achieves (fullSlope w) := by
  obtain ⟨b,hb,he⟩ := full_best w
  have hmz : Maximizes w b := ⟨hb,he⟩
  have hp := hmz.positive hw
  obtain ⟨Z,hZ,hlaw⟩ := one_device exposureLoss_valid hb
  let z := fun i : Step => directions w (exposures i)
  refine ⟨hp,z,Z,hZ,sign_calibration
    (fun d t => sign_prob exposureLoss_valid hZ (measured z d) t) hp ?_⟩
  intro d y
  have hy := hlaw (driveAt w d) y
  rw [full_response hw hm hmz] at hy
  exact hy

theorem protected_one :
    ∃ w, Inside protectedFit.center protectedRadius w ∧
      (∀ v, fullSlope w ≤ fullSlope v) ∧ Achieves (fullSlope w) :=
  protected_minimizer.imp fun _ h => ⟨h.1,h.2,protected_attained h.1.closed h.2⟩

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.reversed_rate
#print axioms QuantumLearning.Receiver.nuisance_null
#print axioms QuantumLearning.Receiver.full_response
#print axioms QuantumLearning.Receiver.Maximizes.positive
#print axioms QuantumLearning.Receiver.protected_attained
#print axioms QuantumLearning.Receiver.protected_one

