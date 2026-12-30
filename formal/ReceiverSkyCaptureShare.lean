import ReceiverSkyAttribution

/-!
# Conditional mass among packets that cross on the examined pass
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- Of the material that crosses with the wave, the fraction whose
initial positions miss in the control. Every packet has the same incoming
mass. This is a ratio of ensemble means under the stated collision rule. -/
def causedShare (p : Uniform.Run) (r : ℝ) :=
  Grain.fraction r (gained p r) / Grain.fraction r (withWave p r)

/-- Subtract matter displaced out of the crossing set as well. -/
def netShare (p : Uniform.Run) (r : ℝ) :=
  (Grain.fraction r (withWave p r) - Grain.fraction r (withoutWave r)) /
    Grain.fraction r (withWave p r)

theorem share_bounds (last phase : ℝ) {r : ℝ} (hr : 0 < r) :
    let p := Uniform.experiment last phase
    1292/10^38 < causedShare p r ∧ causedShare p r < 9668/10^38 ∧
    24831/10^74 < netShare p r ∧ netShare p r < 153724/10^73 ∧
    0 < Grain.fraction r (withWave p r) := by
  intro p
  obtain ⟨h₀,hl,hg,hu,hc,hd,he⟩ := on_pass last phase hr
  have ha : 0 < Grain.fraction r (withWave p r) := by
    change 0 < Grain.fraction r (withWave (Uniform.experiment last phase) r)
    linarith only [hc,hg]
  unfold causedShare netShare
  rw [h₀,lt_div_iff₀ ha,div_lt_iff₀ ha,lt_div_iff₀ ha,div_lt_iff₀ ha]
  unfold p at *
  exact ⟨by linarith only [hl,hg,hc],by linarith only [hu,hg,hc],
    by linarith only [hd,hc],by linarith only [he,hc,hg],ha⟩

/-- Scaling by the mean captured mass gives the same answer as counting
gains directly in the offered population, including zero offered mass. -/
theorem attributed_identity (last phase : ℝ) {r : ℝ} (hr : 0 < r) (M : ℝ) :
    let p := Uniform.experiment last phase
    (M * Grain.fraction r (withWave p r)) * causedShare p r =
      M * Grain.fraction r (gained p r) ∧
    (M * Grain.fraction r (withWave p r)) * netShare p r =
      M * Grain.fraction r (gained p r) - M * Grain.fraction r (lost p r) := by
  intro p
  obtain ⟨h₀,_,_,_,hc,_,_⟩ := on_pass last phase hr
  have hh : 0 < Grain.fraction r (withWave p r) := (share_bounds last phase hr).2.2.2.2
  unfold causedShare netShare
  rw [h₀,← hc]
  constructor
  · field_simp
  · field_simp
    ring

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.share_bounds
#print axioms QuantumLearning.Receiver.Decision.Sky.attributed_identity
