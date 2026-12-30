import DustFieldGridA
import DustFieldGridB
import DustFieldGridC
import DustFieldGridD

/-!
# The original receiving template and all seven sums of squares
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def grid := gridA ++ gridB ++ gridC ++ gridD

theorem grid_size : grid.length = 401 := by
  simp only [grid,List.length_append,countA,countB,countC,countD]

theorem template_columns : panels (grid.map Row.earth) = template := by decide +kernel

theorem earth_energy :
    sumPower Row.earth grid = 29318027143725152266179990946519620606616987000000000000 := by decide +kernel

theorem planet_energy :
    sumPower Row.planet grid = 50188078053151433109631705486288567600000000000000000000 := by decide +kernel

theorem resolved_energy :
    sumPower Row.resolved grid = 649526352536432644884107121128559036685974000000000000000000 := by decide +kernel

theorem orbit_energy :
    sumPower Row.orbit grid = 29282444569685492185621601043875468008000000000000000000 := by decide +kernel

theorem orbitDelta_energy :
    sumPower Row.orbitDelta grid = 24169498484825411718050140685768000000000000000000 := by decide +kernel

theorem coarseDelta_energy :
    sumPower Row.coarseDelta grid = 251330691776276574532097207458065000000000000000000 := by decide +kernel

theorem forceDelta_energy :
    sumPower Row.forceDelta grid = 331568781438999754951786543588589404000000000000000000 := by decide +kernel

end QuantumLearning.Receiver.Grain.Field.Samples

#print axioms QuantumLearning.Receiver.Grain.Field.Samples.grid_size
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.template_columns
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.earth_energy
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.planet_energy
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.resolved_energy
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.orbit_energy
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.orbitDelta_energy
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.coarseDelta_energy
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.forceDelta_energy

