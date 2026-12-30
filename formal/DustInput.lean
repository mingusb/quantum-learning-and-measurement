import DustWave

/-!
# The tabulated Earth–Moon contribution forces a relative displacement
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

def tick : ℝ := 500
def finish : ℝ := 100000

/-- Physical time in seconds and tidal components per square second. -/
def earth (t : ℝ) := ((1:ℝ)/10^70) • wave template (t/tick)

def first : Point := ⟨-270117151592448945802000000,40124084065475346260000000⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
theorem connected_samples : Joined template := by
  unfold Joined
  decide +kernel

theorem earth_continuous : Continuous earth :=
  by
    have hw := continuous_wave connected_samples
    unfold earth
    fun_prop

theorem first_raw : wave template 0 = pair first := by
  exact wave_start _ _

theorem earth_at_start : earth 0 ≠ 0 := by
  rw [earth,zero_div,first_raw]
  apply smul_ne_zero (by norm_num)
  intro he
  have h := congrArg Complex.re he
  norm_num [pair,first] at h

theorem early_displacement {B : ℝ → ℂ → ℂ → ℂ} {x v y u : ℝ → ℂ}
    (h : Trajectory B earth finish x v) (g : Trajectory B absent finish y u)
    (hx : x 0 = y 0) (hv : v 0 = u 0) (hn : x 0 ≠ 0) :
    ∃ δ ∈ Ioc 0 finish, ∀ t ∈ Ioc 0 δ, x t ≠ y t :=
  changed_positions (by norm_num [finish]) h g hx hv hn earth_at_start

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.connected_samples
#print axioms QuantumLearning.Receiver.Grain.earth_continuous
#print axioms QuantumLearning.Receiver.Grain.first_raw
#print axioms QuantumLearning.Receiver.Grain.earth_at_start
#print axioms QuantumLearning.Receiver.Grain.early_displacement

