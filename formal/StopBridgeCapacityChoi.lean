import StopBridgeSlotDilation
import StopBridgeSharp
import StopBridgeMeasuredProfile
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
abbrev Entry (D A : Type) := (D × D) × A

abbrev Labels (C : ι → Operation (Entry D A) B) := Σ i, (C i).aux

def wires (C : ι → Operation (Entry D A) B) (z : Labels C) :
    Matrix (B × A) (D × D) ℂ :=
  Matrix.of fun u j => (C z.1).op z.2 u.1 (j,u.2)

def effect (C : ι → Operation (Entry D A) B) :=
  ∑ i, (C i).pull 1

def Admissible (H : Mat (Entry D A)) :=
  ∀ K : Mat (D × D), Channel K → ∀ X : Mat A, (H * (K ⊗ₖ X)).trace = X.trace

def Normalized (C : ι → Operation (Entry D A) B) := Admissible (effect C)

variable (C : ι → Operation (Entry D A) B)

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] in
theorem effect_entry (i j : D × D) (a b : A) :
    effect C (i,a) (j,b) =
      ((Slot.packed (wires C))ᴴ * Slot.packed (wires C))
        (channelFiber i a) (channelFiber j b) := by
  simp only [effect,Operation.pull,Matrix.mul_one,Matrix.sum_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Slot.packed,Matrix.of_apply,
    Fintype.sum_prod_type,wires,channelFiber]
  rw [sum_comm (f:=fun x : B => _)]
  simp only [Labels,Fintype.sum_sigma]

#print axioms effect_entry
end Phase.MemorySchedule.Capacity
