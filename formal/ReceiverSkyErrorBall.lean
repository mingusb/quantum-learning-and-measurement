import ReceiverSkyS2Odds
import ReceiverDecisionFamilyMinimax

/-!
# Sharp loss for an unknown error in the integrated tidal signal
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The radius is a total weighted error in the waveform. The common
background is a separate linear space. -/
theorem disk_radius (e : E) (N : Submodule ℝ E) {r : ℝ} (h : 0 ≤ r) :
    Family.least (closedBall e r) N = max 0 (infDist e (N : Set E) - r) := by
  let := FiniteDimensional.proper ℝ E
  let d := infDist e (N : Set E)
  obtain ⟨z,hz,hd⟩ := N.isClosed_of_finiteDimensional.exists_infDist_eq_dist N.nonempty e
  apply le_antisymm
  · rcases le_or_gt d r with ha|ha
    · have hh : z ∈ closedBall e r := by rwa [mem_closedBall,dist_comm,← hd]
      apply le_trans (Family.lower N hh)
      rw [infDist_zero_of_mem hz]
      exact le_max_left _ _
    · have hp := h.trans_lt ha
      obtain ⟨y,h₁,h₂⟩ := exists_dist_eq e z
        (div_nonneg (sub_nonneg.mpr ha.le) hp.le) (div_nonneg h hp.le)
        (show (d-r)/d+r/d = 1 by field_simp; ring)
      have hy : y ∈ closedBall e r := by
        rw [mem_closedBall,dist_comm,h₁,← hd]
        exact le_of_eq (div_mul_cancel₀ r hp.ne')
      apply le_trans (Family.lower N hy)
      apply le_trans (infDist_le_dist_of_mem hz)
      rw [h₂,← hd]
      exact le_trans (div_mul_cancel₀ (d-r) hp.ne').le (le_max_right _ _)
  · apply Family.greatest (nonempty_closedBall.mpr h)
    intro a ha
    refine max_le infDist_nonneg ?_
    rw [mem_closedBall,dist_comm] at ha
    have hh := infDist_le_infDist_add_dist (s := (N : Set E)) (x:=e) (y:=a)
    linarith only [ha,hh]

variable {ι : Type} [Fintype ι]

def resilient (e : Tape ι) (N : Submodule ℝ (Tape ι)) (r p : ℝ) : Prop :=
  ∃ R, apparatus.{0} R ∧ ∀ f ∈ closedBall e r, ∀ x ∈ N, p ≤ average_success R f x

theorem robust_odds (e : Tape ι) (N : Submodule ℝ (Tape ι)) {r : ℝ} (hr : 0 ≤ r)
    (hu : infDist e (N : Set _) + r ≤ π/2) (p : ℝ) :
    resilient e N r p ↔ p ≤ (1+Real.sin (max 0 (infDist e (N : Set _) - r)))/2 := by
  have h : Family.Small (closedBall e r) N := by
    intro f hf
    exact infDist_le_infDist_add_dist.trans ((add_le_add le_rfl (mem_closedBall.mp hf)).trans hu)
  have hv := (Family.minimax (nonempty_closedBall.mpr hr) (convex_closedBall e r) h p).1
  rw [Family.value,disk_radius e N hr] at hv
  exact hv

theorem robust_test (e : Tape ι) (N : Submodule ℝ (Tape ι)) {r : ℝ} (hr : 0 ≤ r)
    (hu : infDist e (N : Set _) + r ≤ π/2) :
    (∃ p, 1/2 < p ∧ resilient e N r p) ↔ r < infDist e (N : Set _) := by
  constructor
  · rintro ⟨p,hp,h⟩
    by_contra! hn
    rw [robust_odds e N hr hu,max_eq_left (sub_nonpos.mpr hn),Real.sin_zero,add_zero] at h
    exact hp.not_ge h
  · intro hl
    have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl)
      (by linarith only [hu,hr,Real.pi_pos])
    simp_rw [robust_odds e N hr hu,max_eq_right (sub_nonneg.mpr hl.le)]
    exact ⟨_,by linarith only [hs],le_rfl⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.disk_radius
#print axioms QuantumLearning.Receiver.Decision.Sky.robust_odds
#print axioms QuantumLearning.Receiver.Decision.Sky.robust_test
