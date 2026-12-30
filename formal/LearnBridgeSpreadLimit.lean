import LearnBridgeSpreadEscape
import LearnBridgeLabDiffusion

/-!
# The spreading family converges operationally to vacuum while the atoms do not
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary
namespace Examples
open Calibration Spectrum Lab
variable {n : ℕ} {G r w : ℝ}

theorem spread_diffuses (hr : 0 < r) : Diffuses atTop spread r := by
  intro ε he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*r/ε))] with n hn
  intro w
  refine (spread_band n w hr).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have h : 2*r/ε < (n:ℝ) := hn
  linarith [(div_lt_iff₀ he).mp h]

theorem operational_limit (hg : 0 < G) :
    Tendsto (fun n => distance G id (spread n) (Bands.vacuum Unit zero_le_one)) atTop (𝓝 0) :=
  (vacuum_iff hg zero_le_one zero_lt_one).mpr (spread_diffuses zero_lt_one)

theorem operational_signal (hg : 0 < G) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ distance G id (point n) (Bands.vacuum Unit zero_le_one) := by
  obtain ⟨C,hc,h⟩ := local_vacuum Unit hg (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨1/C,by positivity,fun n => (div_le_iff₀' hc).mpr ?_⟩
  exact (point_band n zero_lt_one).symm.trans_le (h _ _)

#print axioms operational_limit
#print axioms operational_signal

end Examples
end QuantumLearning.Stationary
