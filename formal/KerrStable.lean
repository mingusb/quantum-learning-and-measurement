import KerrCapture

/-!
# Perturbations on the future timelike mass shell
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- The small perturbations can involve all four components. They need not
preserve axial symmetry, the equatorial orbit or zero angular momentum. -/
theorem stable_daughter {b : ℝ} (hb : smallKick b) {X : Type*}
    {F : Filter X} {u : X → Momentum}
    (he : Tendsto (fun x => (u x).e) F (𝓝 (daughter b).e))
    (hl : Tendsto (fun x => (u x).l) F (𝓝 (daughter b).l))
    (hp : Tendsto (fun x => (u x).p) F (𝓝 (daughter b).p))
    (hz : Tendsto (fun x => (u x).z) F (𝓝 (daughter b).z))
    (hm : ∀ᶠ x in F, normSq (u x) = -1) : ∀ᶠ x in F, Captured (u x) := by
  have p := daughter_permit hb
  have d := daughter_state (slow hb)
  have hr : Tendsto (fun x => radialSpeed (u x)) F (𝓝 (radialSpeed (daughter b))) :=
    (hp.const_mul delta).div_const _
  have ht : Tendsto (fun x => futureTime (u x)) F (𝓝 (futureTime (daughter b))) :=
    ((he.const_mul _).sub (hl.const_mul _)).div_const _
  have hq : Tendsto (fun x => (u x).l^2+carter (u x)) F
      (𝓝 ((daughter b).l^2+carter (daughter b))) :=
    (hl.pow 2).add ((hz.const_mul start).pow 2)
  have h₁ : 1-1/(2*start) < (daughter b).e^2 := by
    unfold start
    linarith only [(daughter_energy hb).1]
  have h₂ : (daughter b).l^2 + carter (daughter b) < 1 := by
    simpa [(constants_daughter b).2.1] using (kick_iff (slow hb)).mpr hb
  filter_upwards [hm,ht.eventually (lt_mem_nhds d.future),hr.eventually (gt_mem_nhds d.inwards),
    he.eventually (lt_mem_nhds p.positive),(he.pow 2).eventually (lt_mem_nhds h₁),
    hq.eventually (gt_mem_nhds h₂)] with x hm' ht' hr' he' h₁' h₂'
  exact criterion ⟨hm',ht',hr'⟩ ⟨p.spin,p.start,he',le_of_lt h₁',sq_nonneg _,le_of_lt h₂'⟩

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.stable_daughter

