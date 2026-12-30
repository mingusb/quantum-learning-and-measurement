import ReceiverDecisionTranslate

/-!
# The most similar acceptable pair for a common, unrestricted background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype A]
variable {R : Sensor E A} {e : E} {N : Submodule ℝ E} {G : Set (Pair A)}

theorem common_background (hc : Convex ℝ G) (hg : IsClosed G) (h : meets R e N G) :
    ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2 := by
  obtain ⟨p,hp,hl,hm⟩ := max_affinity hg (h _ N.zero_mem)
    ⟨R.normalized _,R.normalized _⟩
  refine ⟨p,hp,hl,?_⟩
  have hb (z : E) (hz : z ∈ N) :
      Real.arccos (affinity p.1 p.2) ≤ clip ‖e-z‖ := by
    have hu := Real.arccos_le_arccos (translated hc h hm hz)
    rwa [Real.arccos_cos (x:=clip ‖e-z‖) (le_min (norm_nonneg _) (by positivity))
      ((min_le_right _ (π/2)).trans (by linarith [Real.pi_pos]))] at hu
  have hd : Real.arccos (affinity p.1 p.2) ≤ separation e N := by
    apply le_min _ ((hb 0 N.zero_mem).trans (min_le_right _ _))
    rw [Metric.le_infDist (show (N : Set E).Nonempty from ⟨0,N.zero_mem⟩)]
    intro z hz
    rw [dist_eq_norm]
    exact (hb z hz).trans (min_le_left _ _)
  have ha := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
    ((angle_range e N).2.trans (by linarith [Real.pi_pos])) hd
  rwa [Real.cos_arccos (by linarith [affinity_nonneg p.1 p.2]) (affinity_le hl.1 hl.2)] at ha

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.common_background

