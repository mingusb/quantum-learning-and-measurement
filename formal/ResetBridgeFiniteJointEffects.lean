import ResetBridgeFinitePackCarry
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

theorem packed_trim (p : List Port) (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) :
    ∃ h : Trimming p (core p), Literal h ∧ ∀ n, Nonempty (Packing n h.extend) := by
  induction p with
  | nil => exact ⟨.refl hi ho,fun c => ⟨c,.same,fun z hz => ⟨hz,rfl⟩⟩,
      fun _ => ⟨⟨PositiveLinearMap.id _ _,fun _ => rfl⟩⟩⟩
  | cons a p ih =>
    by_cases ha : Fintype.card a.output = 1
    · rw [core,ite_eq_left ha]
      have hi' : Fintype.card a.input * inputDim p ≠ 0 := hi
      have ho' : Fintype.card a.output * outputDim p ≠ 0 := ho
      obtain ⟨h,hl,hp⟩ := ih (mul_ne_zero_iff.mp hi').2 (mul_ne_zero_iff.mp ho').2
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp
        (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hi').1)
      obtain ⟨o,_⟩ := Fintype.card_eq_one_iff.mp ha
      refine ⟨_,hl.adjoin o i ha hi ho,?_⟩
      intro n
      obtain ⟨h'⟩ := hp n
      exact ⟨h'.chain (packPad n a p)⟩
    · rw [core,ite_eq_right ha]
      exact ⟨.refl hi ho,fun c => ⟨c,.same,fun z hz => ⟨hz,rfl⟩⟩,
      fun _ => ⟨⟨PositiveLinearMap.id _ _,fun _ => rfl⟩⟩⟩



def Joint (p : List Port) (F : Ω → Mat (Fin n → history p)) : Prop :=
  (∀ y, (F y).PosSemidef) ∧ _root_.Phase.normalized (portSpace p) (∑ y, F y)

def productLaw (F : Ω → Mat (Fin n → V)) (X : Mat V) (y : Ω) :=
  _root_.Phase.rp (F y) (_root_.Phase.copies n X)

def measurePacked {S : Mat U → Mat V} (g : Packing n S)
    {F : Ω → Mat (Fin n → V)} (hf : ∀ y, (F y).PosSemidef) :
    Block.Tester Ω (Fin n) (Mat (Fin n → U)) where
  effect y := (evaluate _ (hf y)).comp g.apply
  order _ := ⟨Fin.val, Fin.val_injective⟩

omit [Fintype Ω] in
lemma measurePacked_eq {S : Mat U → Mat V} (g : Packing n S)
    {F : Ω → Mat (Fin n → V)} (hf : ∀ y, (F y).PosSemidef)
    (y : Ω) (X : Fin n → Mat U) :
    (measurePacked g hf).effect y ((Registers.wires (Fin n) U).pack univ X) =
      (F y * _root_.Phase.tensor (fun i => S (X i))).trace := by
  rw [Registers.packed]
  change (F y * g.apply (_root_.Phase.tensor X)).trace = _
  rw [g.tensor]

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.packed_trim
#print axioms QuantumLearning.Reset.FinitePorts.measurePacked
#print axioms QuantumLearning.Reset.FinitePorts.measurePacked_eq
