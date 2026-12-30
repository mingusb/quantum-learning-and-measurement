import DustFieldEnergies
import DustFieldScale

/-!
# Absolute tides and three changes of source model on the stored grid
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

theorem earth_rms :
    27039283855 / 10^54 < rms Row.earth grid ∧ rms Row.earth grid < 27039283856 / 10^54 :=
  rms_bound earth_energy grid_size (by norm_num) _ _ (by norm_num)
    (by norm_num [conversion]) (by norm_num [conversion])

theorem planet_rms :
    35377577910 / 10^54 < rms Row.planet grid ∧ rms Row.planet grid < 35377577911 / 10^54 :=
  rms_bound planet_energy grid_size (by norm_num) _ _ (by norm_num)
    (by norm_num [conversion]) (by norm_num [conversion])

theorem resolved_rms :
    40246322380 / 10^52 < rms Row.resolved grid ∧ rms Row.resolved grid < 40246322381 / 10^52 :=
  rms_bound resolved_energy grid_size (by norm_num) _ _ (by norm_num)
    (by norm_num [conversion]) (by norm_num [conversion])

theorem orbitDelta_rms :
    90851092581933 / 10^17 < rms Row.orbitDelta grid / rms Row.orbit grid ∧
    rms Row.orbitDelta grid / rms Row.orbit grid < 90851092581934 / 10^17 :=
  relative_bound orbitDelta_energy orbit_energy grid_size (by norm_num) (by norm_num)
    _ _ (by norm_num) (by norm_num) (by norm_num)

theorem coarseDelta_rms :
    1967090655640 / 10^17 < rms Row.coarseDelta grid / rms Row.resolved grid ∧
    rms Row.coarseDelta grid / rms Row.resolved grid < 1967090655641 / 10^17 :=
  relative_bound coarseDelta_energy resolved_energy grid_size (by norm_num) (by norm_num)
    _ _ (by norm_num) (by norm_num) (by norm_num)

theorem forceDelta_rms :
    7144772892473 / 10^16 < rms Row.forceDelta grid / rms Row.resolved grid ∧
    rms Row.forceDelta grid / rms Row.resolved grid < 7144772892474 / 10^16 :=
  relative_bound forceDelta_energy resolved_energy grid_size (by norm_num) (by norm_num)
    _ _ (by norm_num) (by norm_num) (by norm_num)

end QuantumLearning.Receiver.Grain.Field.Samples

#print axioms QuantumLearning.Receiver.Grain.Field.Samples.earth_rms
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.planet_rms
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.resolved_rms
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.orbitDelta_rms
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.coarseDelta_rms
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.forceDelta_rms

