import GateTetraTable

/-!
# The integer Gram test
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

set_option maxHeartbeats 78000000
set_option maxRecDepth 27000

def ket (g : Label) (i : Space) : ℤ :=
  raw g i.1.1 i.1.2 * raw g i.2.1 i.2.2

def pair (g k : Label) : ℤ :=
  ∑ i : Space, ket g i * ∑ j : Space, w i j * ket k j

theorem pair_exact : ∀ g k : Label,
    pair g k = if g = k then Z*489^4 else 0 := by decide +kernel

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.pair_exact

