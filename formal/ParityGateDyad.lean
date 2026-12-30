import ParityGateBasis

/-!
# The two diagonal mixtures and their Pauli decomposition
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

def wire (A : G) : Port → ℂ := fun u => A u.1 u.2
def ket (A B : G) : KetPair := fun u => wire A u.1 * wire B u.2
def cross {α : Type} (x y : α → ℂ) : Mat α := vecMulVec x (star y)
def pureChoi {α : Type} (x : α → ℂ) := cross x x
def signal (i : Label) := ket (pair i).1 (pair i).2
def chan (i : Label) := pureChoi (signal i)

lemma cross_apply {α : Type} (x y : α → ℂ) (u v) :
    cross x y u v = x u * star (y v) := rfl

lemma pure_pos {α : Type} (x : α → ℂ) : (pureChoi x).PosSemidef :=
  posSemidef_vecMulVec_self_star _

lemma add_outer {α : Type} (x y : α → ℂ) :
    pureChoi (x+y) = pureChoi x + pureChoi y + cross x y + cross y x := by
  ext i j
  simp only [pureChoi,cross_apply,Matrix.add_apply,Pi.add_apply,star_add]
  ring

lemma sub_outer {α : Type} (x y : α → ℂ) :
    pureChoi (x-y) = pureChoi x + pureChoi y - cross x y - cross y x := by
  ext i j
  simp only [pureChoi,cross_apply,Matrix.sub_apply,Matrix.add_apply,Pi.sub_apply,star_sub]
  ring

lemma polarization {α : Type} (x y : α → ℂ) :
    pureChoi ((1/2:ℂ) • (x-y)) + pureChoi ((1/2:ℂ) • (x+y)) =
      (1/2:ℂ) • (pureChoi x + pureChoi y) := by
  ext i j
  simp [pureChoi,cross_apply]
  ring

lemma pq_components :
    ket P Q = (1/2:ℂ) • ((ket X X - ket Y Y) - (ket X Y - ket Y X)) ∧
    ket Q P = (1/2:ℂ) • ((ket X X - ket Y Y) + (ket X Y - ket Y X)) := by
  constructor <;> funext z <;>
    simp only [ket,wire,P,Q,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Pi.smul_apply,
      Pi.sub_apply,Pi.add_apply,smul_eq_mul] <;>
    rw [mul_mul_mul_comm,← pow_two,tau_square] <;> ring

lemma pq_dyads :
    pureChoi (ket P Q) + pureChoi (ket Q P) =
    (1/2:ℂ) • (pureChoi (ket X X - ket Y Y) + pureChoi (ket X Y - ket Y X)) := by
  rw [pq_components.1,pq_components.2,polarization]

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.cross_apply
#print axioms QuantumLearning.SwitchParity.pure_pos
#print axioms QuantumLearning.SwitchParity.add_outer
#print axioms QuantumLearning.SwitchParity.sub_outer
#print axioms QuantumLearning.SwitchParity.polarization
#print axioms QuantumLearning.SwitchParity.pq_components
#print axioms QuantumLearning.SwitchParity.pq_dyads

