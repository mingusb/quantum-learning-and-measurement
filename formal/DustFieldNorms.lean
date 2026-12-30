import DustFieldEnergies
import DustFieldSimpson

/-!
# Verification of all 1,203 brackets and their weights
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

theorem earth_radii : checked Row.earth Row.rEarth grid.zipIdx = true := by decide +kernel

theorem earth_limits :
    radiiSum Row.rEarth grid.zipIdx = 324465973718708005873165118832 ∧
    radiiSum (fun e => Row.rEarth e + 1) grid.zipIdx = 324465973718708005873165120032 := by
  decide +kernel

theorem planet_radii : checked Row.planet Row.rPlanet grid.zipIdx = true := by decide +kernel

theorem planet_limits :
    radiiSum Row.rPlanet grid.zipIdx = 424495250099750870409919661957 ∧
    radiiSum (fun e => Row.rPlanet e + 1) grid.zipIdx = 424495250099750870409919663157 := by
  decide +kernel

theorem resolved_radii : checked Row.resolved Row.rResolved grid.zipIdx = true := by decide +kernel

theorem resolved_limits :
    radiiSum Row.rResolved grid.zipIdx = 43508920004293114246807238948353 ∧
    radiiSum (fun e => Row.rResolved e + 1) grid.zipIdx = 43508920004293114246807238949553 := by
  decide +kernel

end QuantumLearning.Receiver.Grain.Field.Samples

#print axioms QuantumLearning.Receiver.Grain.Field.Samples.earth_radii
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.earth_limits
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.planet_radii
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.planet_limits
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.resolved_radii
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.resolved_limits

