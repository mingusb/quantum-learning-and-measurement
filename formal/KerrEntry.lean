import KerrExterior

/-!
# The first visit to the horizon is a transverse inward crossing
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- Continuation of the radial equation is requested only in the exterior.
The upper endpoint is the time in the sufficient condition. -/
structure Flight (a R e l q : ℝ) (r v s : ℝ → ℝ) : Prop where
  start : r 0 = R
  inward : v 0 < 0
  regular : ContinuousOn v (Icc 0 (limitTime a R))
  velocity : ∀ t ∈ Icc 0 (limitTime a R), HasDerivAt r (v t) t
  sigma : ∀ t ∈ Icc 0 (limitTime a R), horizon a ≤ r t → s t ∈ Icc 0 (2*(r t)^2)
  separated : ∀ t ∈ Icc 0 (limitTime a R), horizon a ≤ r t →
    s t ^ 2 * v t ^ 2 = radial a e l q (r t)

/-- Side conditions on the metric factor follow directly from the latitude. -/
theorem latitude_factor {r a z : ℝ} (ha : a^2 ≤ 1) (hz : z^2 ≤ 1)
    (hr : horizon a ≤ r) :
    r^2 + a^2*z^2 ∈ Icc 0 (2*r^2) := by
  have hb := (horizon_bounds a).1.trans hr
  have h := mul_le_mul_of_nonneg_left hz (sq_nonneg a)
  constructor
  · positivity
  · nlinarith

variable {a R e l q : ℝ} {r v s : ℝ → ℝ}

theorem first_visit (h : Permit a R e l q) (f : Flight a R e l q r v s) :
    ∃ u ∈ Ioc 0 (limitTime a R), r u = horizon a ∧
      ∀ t ∈ Ico 0 u, horizon a < r t := by
  have hR := h.start
  have ht := time_pos hR a
  have hb := horizon_bounds a
  have hext := hb.2.trans_lt hR
  have hh : horizon a < r 0 := f.start.symm ▸ hext
  have hd : limitTime a (r 0) ≤ limitTime a R := by rw [f.start]
  obtain ⟨x,hx,hxe⟩ := reaches_by h.spin (by rw [f.start]; exact hR.le) ht hb.1 hh
    (by rw [f.start]; exact h.energy) h.carter h.angle f.sigma f.regular f.inward
    f.velocity f.separated hd
  have hc : ContinuousOn r (Icc 0 (limitTime a R)) :=
    continuousOn_of_forall_continuousAt fun y hy => (f.velocity y hy).continuousAt
  have hc' := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := horizon a))
  have hc'' := isCompact_Icc.of_isClosed_subset hc' inter_subset_left
  obtain ⟨u,hu,hmin⟩ := hc''.exists_isLeast ⟨x,hx,hxe.le⟩
  have u₀ : 0 < u := lt_of_le_of_ne hu.1.1 (by
    rintro rfl
    exact not_lt.mpr (show r 0 ≤ horizon a from hu.2) hh)
  have hy : ∀ y ∈ Ico 0 u, horizon a < r y := by
    intro y hy
    by_contra! hp
    exact (not_le.mpr hy.2) (hmin ⟨⟨hy.1,hy.2.le.trans hu.1.2⟩,hp⟩)
  have hu' : r u ≤ horizon a := hu.2
  have sub : Icc 0 u ⊆ Icc 0 (limitTime a R) := Icc_subset_Icc_right hu.1.2
  obtain ⟨y,hyt,hye⟩ := intermediate_value_Icc' u₀.le (hc.mono sub)
    (show horizon a ∈ Icc (r u) (r 0) from ⟨hu',hh.le⟩)
  have heq : y = u := hyt.2.antisymm (hmin ⟨sub hyt,hye.le⟩)
  exact ⟨u,⟨u₀,hu.1.2⟩,heq ▸ hye,hy⟩

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.latitude_factor
#print axioms QuantumLearning.Tidal.Flow.first_visit

