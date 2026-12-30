import ParityGateOverlap
import ParityGatePaths
import ParityGateAxis
import ParityGateProjectors
import ParityGateAchieve

/-!
# Link the optimal local instrument to the adaptive circuit model
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

def ordered : Recipe where
  prep := bell 1
  step := bridge
  read := rowK signedMeter
  init := bell_start
  mid := bridge_iso
  final := rows_complete meter_hermitian meter_iso

lemma read_coordinates (x : Col Joint) :
    response (rowK signedMeter) x = expectation (decoderᴴ * x) := by
  rw [rows_mean meter_hermitian meter_iso,expectation,overlapL]
  simp only [signedMeter,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem ordered_mean (k : Label) :
    ordered.signed k = expectation (out (pair k).1 (pair k).2) := by
  change response (rowK signedMeter) (beam (bell 1) bridge k) = _
  rw [read_coordinates,beam,first_action]
  rfl
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.read_coordinates
#print axioms QuantumLearning.SwitchParity.ordered_mean
