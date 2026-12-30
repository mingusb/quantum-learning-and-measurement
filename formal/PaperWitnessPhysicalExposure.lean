import DustPast
import DustDisplacement

/-!
# A retarded wave and a concrete no-wave control (S47–48)
-/

noncomputable section
namespace QuantumLearning.PaperWitness.Physical

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- Initial separation along the second transverse axis. -/
def offset : ℂ := (diameter : ℂ) * Complex.I

/-- The initial points are a nonzero contact diameter apart. -/
theorem offset_norm : ‖offset‖ = diameter := by
  rw [offset, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos diameter_pos]

/-- In the absence of the incident field the control trajectory stays at rest. -/
theorem at_rest (b : ℂ) : Trajectory vacuum absent finish (fun _ => b) (fun _ => 0) := by
  constructor
  · exact fun t _ => hasDerivAt_const t b
  · intro t _
    simpa [vacuum, absent, pull] using hasDerivAt_const t (0 : ℂ)

/-- Both histories exist, start together, and differ at every positive time
of a completed exposure with nonzero orbital phase and transverse offset. -/
theorem paired_exposure :
    let last := 2*finish + flight
    let o := solar (last-finish) (π / 6)
    Radiates o.source o.incident ∧ o.epoch + finish = last ∧
    (∀ t ∈ Icc 0 finish, o.epoch+t-o.delay < o.epoch+t ∧ o.epoch+t ≤ last) ∧
    ∃ x v y u, Trajectory vacuum o.incident finish x v ∧ Trajectory vacuum absent finish y u ∧
      x 0 = y 0 ∧ ‖x 0‖ = diameter ∧ v 0 = 0 ∧ u 0 = 0 ∧
      (∀ t ∈ Ioc 0 finish, x t ≠ y t) ∧
      3/10^41 ≤ ‖x finish-y finish‖ ∧ ‖x finish-y finish‖ ≤ 228/10^42 := by
  intro last o
  obtain ⟨hr, he, hd, x, v, hx, hb, hv, _, hg⟩ := solar_history last (π / 6) offset offset_norm
  exact ⟨hr, he, hd, x, v, _, _, hx, at_rest offset, hb, by rw [hb,offset_norm],
    hv, rfl, hg _ _ (at_rest offset) rfl rfl⟩

/-- The tabulated history also separates from a fully specified control. -/
theorem paired_tabulation : ∃ x v y u,
    Trajectory vacuum earth finish x v ∧ Trajectory vacuum absent finish y u ∧
    x 0 = y 0 ∧ x 0 = (diameter : ℂ) ∧ v 0 = 0 ∧ u 0 = 0 ∧
    x finish ≠ y finish ∧ lowerMetres < ‖x finish-y finish‖ ∧
    ‖x finish-y finish‖ < upperMetres := by
  obtain ⟨x,v,hx,hb,hv,hd,h⟩ := concrete_motion
  exact ⟨x,v,_,_,hx,at_rest (x 0),rfl,hb,hv,rfl,hd,h⟩

end QuantumLearning.PaperWitness.Physical

#print axioms QuantumLearning.PaperWitness.Physical.offset_norm
#print axioms QuantumLearning.PaperWitness.Physical.at_rest
#print axioms QuantumLearning.PaperWitness.Physical.paired_exposure
#print axioms QuantumLearning.PaperWitness.Physical.paired_tabulation
