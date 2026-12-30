import ReceiverSkyQuarter

/-!
# What is and is not determined by the total number of Kerr crossings
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Tidal.Flow

theorem count_bounds (last p : ℝ) {r : ℝ} (hr : 0 < r) :
    6208/10^74 < arrivals last p r-1/4 ∧ arrivals last p r-1/4 < 38431/10^73 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,h1,h2⟩ := Uniform.epoch_contacts last p hr
  rw [he] at h1 h2
  exact ⟨h1,h2⟩

def tideCrossing (last p r b : ℝ) :=
  Grain.fraction r (crossed ((Uniform.experiment last p).meets r) b)

def freeCrossing (r b : ℝ) := Grain.fraction r (crossed (Grain.reference r) b)

theorem same_total {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) :
    let e := last-finish
    let w := tideCrossing last p r b - freeCrossing r b
    6208/10^74 < w ∧ w < 38431/10^73 ∧
    tideCrossing last (p+π/2) r b = tideCrossing last p r b ∧
    observed (middle e (p+π/2)) ≠ observed (middle e p) ∧
    (∀ z : ℂ, ‖z‖ = diameter →
      ¬ EqOn ((Uniform.experiment last (p+π/2)).track z)
        ((Uniform.experiment last p).track z) (Icc 0 finish)) := by
  intro e w
  have hr' : freeCrossing r b = 1/4 := by
    rw [freeCrossing,crossing_record _ hb]
    exact ((Uniform.experiment last p).net_fraction hr).1
  have hp (u : ℝ) : tideCrossing last u r b = arrivals last u r := by
    rw [tideCrossing,crossing_record _ hb]
    rfl
  have hh : middle e (p+π/2) = middle e p+π := by
    simp only [middle,solar,Orbit.angle]
    ring
  have hne : observed (middle e (p+π/2)) ≠ observed (middle e p) := by
    rw [hh,ne_eq,record_eq_iff]
    exact signed_distinct _
  have hw : w = arrivals last p r-1/4 := by unfold w; rw [hp,hr']
  rw [hw,hp,hp]
  refine ⟨(count_bounds last p hr).1,(count_bounds last p hr).2,
    opposite_counts last p hr,hne,?_⟩
  intro z hz he
  have g (u : ℝ) : History last u z ((Uniform.experiment last u).track z)
      ((Uniform.experiment last u).speed z) := (Uniform.experiment last u).motion z
  exact hne ((equivalence hz (g (p+π/2)) (g p)).mp he)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.count_bounds
#print axioms QuantumLearning.Receiver.Decision.Sky.same_total
