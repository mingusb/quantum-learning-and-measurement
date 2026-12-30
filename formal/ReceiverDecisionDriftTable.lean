import ReceiverDecisionDriftDistance
import ReceiverDecisionDriftForeground400
import ReceiverDecisionDriftOffset400
import ReceiverDecisionDriftDrift400
import ReceiverDecisionDriftCombined400
import ReceiverDecisionDriftCurvature400
import ReceiverDecisionDriftForeground200
import ReceiverDecisionDriftOffset200
import ReceiverDecisionDriftDrift200
import ReceiverDecisionDriftCombined200
import ReceiverDecisionDriftCurvature200
import ReceiverDecisionDriftForeground100
import ReceiverDecisionDriftOffset100
import ReceiverDecisionDriftDrift100
import ReceiverDecisionDriftCombined100
import ReceiverDecisionDriftCurvature100

/-!
# All eighteen fractions for the three sampling intervals
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


theorem fine_intervals {k : ℝ} (hk : 0 < k) :
    fraction knownOnly fine k = 1 ∧
    (frac 952790518822764 ≤ fraction foreground fine k ∧ fraction foreground fine k ≤ frac 952790544181499) ∧
    (frac 5679446519602 ≤ fraction offset fine k ∧ fraction offset fine k ≤ frac 5679446629345) ∧
    (frac 60788707208 ≤ fraction drift fine k ∧ fraction drift fine k ≤ frac 60788710722) ∧
    (frac 59204513467 ≤ fraction combined fine k ∧ fraction combined fine k ≤ frac 59204513551) ∧
    (frac 74095968 ≤ fraction curvature fine k ∧ fraction curvature fine k ≤ frac 74095970) := by
  have h := ratio hk (known_bracket bracketOffset400.1)
  have hp : frac places = 1 := by norm_num [frac,places]
  rw [hp] at h
  exact ⟨le_antisymm h.2 h.1,
    ratio hk bracketForeground400,
    ratio hk bracketOffset400,
    ratio hk bracketDrift400,
    ratio hk bracketCombined400,
    ratio hk bracketCurvature400⟩

theorem half_intervals {k : ℝ} (hk : 0 < k) :
    fraction knownOnly half k = 1 ∧
    (frac 952790996377312 ≤ fraction foreground half k ∧ fraction foreground half k ≤ frac 952791004014886) ∧
    (frac 5679452255106 ≤ fraction offset half k ∧ fraction offset half k ≤ frac 5679452281320) ∧
    (frac 60788710468 ≤ fraction drift half k ∧ fraction drift half k ≤ frac 60788710651) ∧
    (frac 59203100341 ≤ fraction combined half k ∧ fraction combined half k ≤ frac 59203100490) ∧
    (frac 74097934 ≤ fraction curvature half k ∧ fraction curvature half k ≤ frac 74097935) := by
  have h := ratio hk (known_bracket bracketOffset200.1)
  have hp : frac places = 1 := by norm_num [frac,places]
  rw [hp] at h
  exact ⟨le_antisymm h.2 h.1,
    ratio hk bracketForeground200,
    ratio hk bracketOffset200,
    ratio hk bracketDrift200,
    ratio hk bracketCombined200,
    ratio hk bracketCurvature200⟩

theorem coarse_intervals {k : ℝ} (hk : 0 < k) :
    fraction knownOnly coarse k = 1 ∧
    (frac 952797237972878 ≤ fraction foreground coarse k ∧ fraction foreground coarse k ≤ frac 952797245257651) ∧
    (frac 5679453384935 ≤ fraction offset coarse k ∧ fraction offset coarse k ≤ frac 5679453392111) ∧
    (frac 60756287483 ≤ fraction drift coarse k ∧ fraction drift coarse k ≤ frac 60756287600) ∧
    (frac 59183802281 ≤ fraction combined coarse k ∧ fraction combined coarse k ≤ frac 59183803009) ∧
    (frac 74025863 ≤ fraction curvature coarse k ∧ fraction curvature coarse k ≤ frac 74025865) := by
  have h := ratio hk (known_bracket bracketOffset100.1)
  have hp : frac places = 1 := by norm_num [frac,places]
  rw [hp] at h
  exact ⟨le_antisymm h.2 h.1,
    ratio hk bracketForeground100,
    ratio hk bracketOffset100,
    ratio hk bracketDrift100,
    ratio hk bracketCombined100,
    ratio hk bracketCurvature100⟩

end QuantumLearning.Receiver.Decision.Drift

#print axioms QuantumLearning.Receiver.Decision.Drift.fine_intervals
#print axioms QuantumLearning.Receiver.Decision.Drift.half_intervals
#print axioms QuantumLearning.Receiver.Decision.Drift.coarse_intervals

