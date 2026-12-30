import ReceiverDecisionCommon
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# A single allowed phase independent of the background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Phase (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  eval : E →ₗ[ℝ] ℝ
  bound : ∀ x, |eval x| ≤ ‖x‖

def Rejects (L : Phase E) (N : Submodule ℝ E) := ∀ x ∈ N, L.eval x = 0

theorem quotient_distance (e : E) (N : Submodule ℝ E) :
    ‖N.mkQ e‖ = Metric.infDist e (N : Set E) :=
  QuotientAddGroup.norm_mk (S:=N.toAddSubgroup) e

theorem phase_max (e : E) (N : Submodule ℝ E) :
    ∃ L : Phase E, Rejects L N ∧ L.eval e = Metric.infDist e (N : Set E) := by
  obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℝ (N.mkQ e)
  let g := f.toLinearMap.comp N.mkQ
  have hb (x : E) : |g x| ≤ ‖x‖ := by
    change |f (N.mkQ x)| ≤ ‖x‖
    rw [← Real.norm_eq_abs]
    refine (f.le_opNorm _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hf).trans
      (Submodule.Quotient.norm_mk_le N x)
  refine ⟨⟨g,hb⟩,fun x hx => ?_,?_⟩
  · change f (N.mkQ x) = 0
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero N).mpr hx,map_zero]
  · change f (N.mkQ e) = _
    rw [he,quotient_distance]
    rfl

theorem phase_le (L : Phase E) {N : Submodule ℝ E} (h : Rejects L N) (e : E) :
    |L.eval e| ≤ Metric.infDist e (N : Set E) := by
  rw [Metric.le_infDist (show (N : Set E).Nonempty from ⟨0,N.zero_mem⟩)]
  intro z hz
  have hu := L.bound (e-z)
  rw [map_sub,h z hz,sub_zero] at hu
  rwa [dist_eq_norm]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.quotient_distance
#print axioms QuantumLearning.Receiver.Decision.phase_max
#print axioms QuantumLearning.Receiver.Decision.phase_le

