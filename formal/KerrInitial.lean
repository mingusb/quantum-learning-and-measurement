import KerrPlunge

/-!
# Checking the specified outgoing four-momentum against the constructed path
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

variable {u : Momentum}

theorem start_metric (p : Drop u) : sigma u 0 = start^2 := by
  simp [sigma,radius,(equator_start p).1]

theorem start_radial (p : Drop u) : plungeV u 0 = radialSpeed u := by
  have hp : 0 < start^2 := by norm_num [start]
  have hm : delta*u.p < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ hp).mp p.state.inwards
  have hf : factor u 0 = (delta*u.p)^2 := by
    simpa [factor,radius] using ((shell_iff u).mp p.state.shell).symm
  unfold plungeV radialSpeed
  rw [distance_initial p,proper_inverse p chart_domain.zero,start_metric p,hf,
    Real.sqrt_sq_eq_abs,abs_of_neg hm,neg_div,neg_neg]

theorem start_polar (p : Drop u) :
    plungeAngle u 0 = 0 ∧ HasDerivAt (plungeAngle u) (u.z/start) 0 := by
  obtain ⟨h₀,h₁⟩ := time_order p
  obtain ⟨hd,_⟩ := angular_plunge p (left_mem_Icc.mpr (h₀.trans h₁).le)
  rw [distance_initial p,(equator_start p).2,start_metric p] at hd
  have hz : inclination u/start^2 = u.z/start := by
    unfold inclination start
    ring
  rw [hz] at hd
  exact ⟨by rw [plungeAngle,distance_initial p,(equator_start p).1],hd⟩

theorem solution (p : Drop u) :
    plungeR u 0 = start ∧ plungeV u 0 = radialSpeed u ∧
    plungeAngle u 0 = 0 ∧ HasDerivAt (plungeAngle u) (u.z/start) 0 ∧
    Passes spin start (plungeR u) (plungeV u) ∧
    plungeR u (interiorTime u) = 1.65 :=
  ⟨(radial_times p).1,start_radial p,(start_polar p).1,(start_polar p).2,
    below p,(radial_times p).2.2⟩

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.start_metric
#print axioms QuantumLearning.Tidal.Flow.start_radial
#print axioms QuantumLearning.Tidal.Flow.start_polar
#print axioms QuantumLearning.Tidal.Flow.solution

