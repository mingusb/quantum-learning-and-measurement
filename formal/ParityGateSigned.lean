import ParityGateDyad

/-!
# The signed pair average of the eight labelled gate choices
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

def contrast : Mat Space := (1/8 : ℂ) • ∑ i : Label, (sign i : ℂ) • chan i
def mixed : Mat Space := (1/8 : ℂ) • ∑ i : Label, chan i

def raysP := ket X X + ket Y Y
def raysM := ket X Y - ket Y X
def xi := ket X 1
def yz := ket Y Z
def ix := ket 1 X
def zy := ket Z Y

lemma signed_table : contrast = (1/8 : ℂ) •
    (pureChoi (ket X X)+pureChoi (ket Y Y)+pureChoi xi+pureChoi ix-
      (pureChoi (ket P Q)+pureChoi (ket Q P))-pureChoi yz-pureChoi zy) := by
  unfold contrast
  congr 1
  rw [show (Finset.univ : Finset Label) = {0,1,2,3,4,5,6,7} by decide]
  norm_num [sign,negBit,chan,signal,pair,ix,xi,zy,yz]
  abel

theorem signed_dyads :
    contrast = (1/8:ℂ) • ((1/2:ℂ) • pureChoi raysP - (1/2:ℂ) • pureChoi raysM +
      pureChoi xi - pureChoi yz + pureChoi ix - pureChoi zy) := by
  rw [signed_table,pq_dyads,raysP,raysM,add_outer,sub_outer]
  module

def transposePort (i : Label) : Label := ![0,1,3,2,5,4,7,6] i

lemma exchange : Function.Involutive transposePort := by intro i; fin_cases i <;> rfl

lemma oppositeNames : ∀ i, pair (transposePort i) = (pair i).swap ∧
    negBit (transposePort i) = negBit i := by
  intro i
  fin_cases i <;> exact ⟨rfl,rfl⟩

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.signed_table
#print axioms QuantumLearning.SwitchParity.signed_dyads
#print axioms QuantumLearning.SwitchParity.exchange
#print axioms QuantumLearning.SwitchParity.oppositeNames

