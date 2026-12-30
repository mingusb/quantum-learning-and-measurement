import DustFieldEnergies
import DustFieldExcursion

/-!
# All three displacement entries for the same interval and diameter
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def curve (f : Row → Point) := panels (grid.map f)

theorem same_exposure : interpolate (curve Row.earth) = earth := by
  rw [curve,template_columns]
  rfl

theorem earth_travel :
    20347409332/10^50 < travel (curve Row.earth) ∧
    travel (curve Row.earth) < 20347409333/10^50 := by
  rw [curve,template_columns]
  exact travel_bounds connected_samples template_size exact_numerator _ _ (by norm_num)
    (by norm_num [tick,numerator]) (by norm_num [tick,numerator])

theorem planet_panels :
    Joined (curve Row.planet) ∧ (curve Row.planet).length = 200 ∧
    weighted (curve Row.planet) = ⟨81388681968451739678200000000000,-26310529406571882853120000000000⟩ := by
  unfold Joined
  decide +kernel

theorem planet_travel :
    26729916362/10^50 < travel (curve Row.planet) ∧
    travel (curve Row.planet) < 26729916363/10^50 := by
  obtain ⟨hj,hn,hp⟩ := planet_panels
  exact travel_bounds hj hn hp _ _ (by norm_num) (by norm_num [tick]) (by norm_num [tick])

theorem resolved_panels :
    Joined (curve Row.resolved) ∧ (curve Row.resolved).length = 200 ∧
    weighted (curve Row.resolved) = ⟨-2119042322437577635822600000000000,-425180718288691891026960000000000⟩ := by
  unfold Joined
  decide +kernel

theorem resolved_travel :
    67539911576/10^49 < travel (curve Row.resolved) ∧
    travel (curve Row.resolved) < 67539911577/10^49 := by
  obtain ⟨hj,hn,hp⟩ := resolved_panels
  exact travel_bounds hj hn hp _ _ (by norm_num) (by norm_num [tick]) (by norm_num [tick])

end QuantumLearning.Receiver.Grain.Field.Samples

#print axioms QuantumLearning.Receiver.Grain.Field.Samples.same_exposure
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.earth_travel
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.planet_panels
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.planet_travel
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.resolved_panels
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.resolved_travel

