import GateTetraTable

/-!
# Recovering all entries from the two printed tables
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

def six : Matrix (Fin 6) (Fin 6) ℤ :=
    !![4, 3, 12, -2, -2, 0;
    3, 14, 7, 0, 12, 7;
    12, 7, 14, 3, 0, 7;
    -2, 0, 3, 4, -2, 12;
    -2, 12, 0, -2, 4, 3;
    0, 7, 7, 12, 3, 14]

def seven : Matrix (Fin 7) (Fin 7) ℤ :=
    !![30, 14, 15, -12, 5, -19, -7;
    14, 24, 15, 10, 10, -29, 10;
    15, 15, 34, -9, 9, -22, 14;
    -12, 10, -9, 16, 2, 5, 3;
    5, 10, 9, 2, 17, -15, 2;
    -19, -29, -22, 5, -15, 36, -13;
    -7, 10, 14, 3, 2, -13, 17]

def places6 : Fin 6 → ℕ := ![5,7,11,15,19,21]
def places7 : Fin 7 → ℕ := ![0,4,8,10,12,20,24]

def translate (t : D) (p : ℕ) : ℕ :=
  9*((p/9 + t.val)%3) + 3*((p/3 + t.val)%3) + (p + t.val)%3

def place {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (idx : Fin m → ℕ) (i j : Core) : ℤ :=
  ∑ k, if (address i).val = idx k then
      (∑ l, if (address j).val = idx l then A k l else 0) else 0

theorem table_exact : ∀ i j : Core,
    N i j = place six places6 i j + ∑ t : D, place seven (translate t ∘ places7) i j := by
  decide +kernel

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.table_exact

