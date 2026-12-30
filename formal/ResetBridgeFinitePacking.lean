import ResetBridgeFiniteJointLower
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open Finset
variable {B P κ Ω I D T A : Type}
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D]
  {n : ℕ} {ε η : ℝ}
  {H : Mat (Half B × P)} {ha : Admissible H}
  {t : Block.Tester Ω I (Mat D)} {w : Wires I (B × P) (Mat D)}
  {q : Coordinates (Half B × P) κ}
open QuantumLearning.CombFactor
variable {p q' : List Port} {pre : Earlier T}
  {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {e : history p ≃ B × T × A}

def evaluate (F : Mat U) (hf : F.PosSemidef) : Mat U →ₚ[ℂ] ℂ where
  toFun X := (F * X).trace
  map_add' _ _ := by rw [mul_add,trace_add]
  map_smul' _ _ := by rw [mul_smul_comm,trace_smul]; rfl
  monotone' := by
    intro X Y h
    have hp := Registers.trace_positive
      (Matrix.nonneg_iff_posSemidef.mpr hf) (sub_nonneg.mpr h)
    rwa [Matrix.mul_sub,trace_sub,sub_nonneg] at hp

def indexMap (e : U ≃ V) : Mat V →ₚ[ℂ] Mat U where
  toFun := arrange e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' := by
    intro X Y h
    rw [← sub_nonneg]
    change 0 ≤ arrange e (Y-X)
    exact Matrix.nonneg_iff_posSemidef.mpr ((arrange_pos _ _).mpr
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)))

structure Packing (n : ℕ) (S : Mat U → Mat V) where
  apply : Mat (Fin n → U) →ₚ[ℂ] Mat (Fin n → V)
  tensor : ∀ X : Fin n → Mat U,
    apply (_root_.Phase.tensor X) = _root_.Phase.tensor (fun i => S (X i))

def packIndex (n : ℕ) (e : V ≃ U) : Packing n (arrange e) where
  apply := indexMap ((Equiv.refl (Fin n)).arrowCongr e)
  tensor _ := rfl

def Packing.chain {S : Mat U → Mat V} {R : Mat V → Mat D}
    (u : Packing n S) (v : Packing n R) : Packing n (R ∘ S) where
  apply := v.apply.comp u.apply
  tensor X := by
    change v.apply (u.apply _) = _
    rw [u.tensor,v.tensor]
    rfl

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.evaluate
#print axioms QuantumLearning.Reset.FinitePorts.indexMap
#print axioms QuantumLearning.Reset.FinitePorts.packIndex
#print axioms QuantumLearning.Reset.FinitePorts.Packing.chain
