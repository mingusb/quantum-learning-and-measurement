import DustRanges

/-!
# Displacement throughout the exposure, for every epoch and phase
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000
namespace Orbit
variable (o : Orbit)

variable {x v : ℝ → ℂ} {b : ℂ}

theorem phase_free (ho : o.Band) (h : Trajectory vacuum o.incident finish x v)
    (hx : x 0 = b) (hv : v 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 finish) :
    (2/10^45)*t^2*‖b‖ ≤ ‖x t-b‖ ∧ ‖x t-b‖ ≤ (152/10^46)*t^2*‖b‖ := by
  obtain ⟨hl,hu⟩ := o.motion_bounds h hx hv ht (o.duration ho ht)
  have he := o.bound_error ho ht
  have hs := o.minor ho
  have hc := o.ceiling ho
  have ha := o.arc_bound ho ht
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hl
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg t),
      mul_le_mul_of_nonneg_left ha (sq_nonneg t),he,sq_nonneg t]
  · refine hu.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg t),he,sq_nonneg t]

theorem all_times (ho : o.Band) (h : Trajectory vacuum o.incident finish x v)
    (hx : x 0 = b) (hv : v 0 = 0) (hb : b ≠ 0) :
    ∀ t ∈ Ioc 0 finish, x t ≠ b := by
  intro t ht
  have hl := (o.phase_free ho h hx hv (Ioc_subset_Icc_self ht)).1
  have hp := norm_pos_iff.mpr hb
  have ht0 := ht.1
  exact sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hl))

theorem final_size (ho : o.Band) (h : Trajectory vacuum o.incident finish x v)
    (hx : x 0 = b) (hv : v 0 = 0) (hb : ‖b‖ = diameter) :
    3/10^41 ≤ ‖x finish-b‖ ∧ ‖x finish-b‖ ≤ 228/10^42 := by
  obtain ⟨hl,hu⟩ := o.phase_free ho h hx hv (right_mem_Icc.mpr duration_pos.le)
  rw [hb] at hl hu
  have l : (2:ℝ)/10^45 * finish^2 * diameter = 3/10^41 := by norm_num [diameter,finish]
  have u : (152:ℝ)/10^46 * finish^2 * diameter = 228/10^42 := by norm_num [diameter,finish]
  exact ⟨l.symm.trans_le hl,hu.trans_eq u⟩

end Orbit

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.Orbit.phase_free
#print axioms QuantumLearning.Receiver.Grain.Orbit.all_times
#print axioms QuantumLearning.Receiver.Grain.Orbit.final_size

