import ReceiverDecisionCutoffDetection
import ReceiverDecisionCutoffKnown
import ReceiverDecisionCutoffForeground
import ReceiverDecisionCutoffOffset
import ReceiverDecisionCutoffDrift
import ReceiverDecisionCutoffCombined
import ReceiverDecisionCutoffCurvature

/-!
# All six operational error thresholds and the comparison at 0.01 per cent
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def Boundary (m : Mask) (a b : ℕ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ 2 →
    ((δ < cutoff a → Better m δ average_success ∧ Better m δ either_sign) ∧
     (cutoff b ≤ δ → ¬ Better m δ average_success ∧ ¬ Better m δ either_sign))

theorem boundary {a b : ℕ} {m : Mask} (h : Thresholds m a b) : Boundary m a b := by
  intro δ hd hu
  obtain ⟨ha,_,hb⟩ := exact_test m hd hu
  rw [ha,hb]
  constructor
  · intro hl
    exact ⟨separated h hd hl,separated h hd hl⟩
  · intro hh
    simp [Identify,masked h hh]

theorem boundaries :
    Boundary knownOnly 100995849767146165469 100995849767146165470 ∧
    Boundary foreground 100623811269651780983 100623811269651780984 ∧
    Boundary offset 1135928586452451496 1135928586452451497 ∧
    Boundary drift 12157093131954391 12157093131954392 ∧
    Boundary combined 11719782899896141 11719782899896142 ∧
    Boundary curvature 17508144507487 17508144507488 :=
  ⟨boundary boundKnown,
   boundary boundForeground,
   boundary boundOffset,
   boundary boundDrift,
   boundary boundCombined,
   boundary boundCurvature⟩

theorem fixed_error :
    Better combined (1/10000) either_sign ∧
      ¬ Better curvature (1/10000) average_success := by
  constructor
  · exact ((boundary boundCombined _ (by norm_num) (by norm_num)).1
      (by norm_num [cutoff,units])).2
  · exact ((boundary boundCurvature _ (by norm_num) (by norm_num)).2
      (by norm_num [cutoff,units])).1

end QuantumLearning.Receiver.Decision.Drift.Cutoff

#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.boundary
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.boundaries
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.fixed_error

