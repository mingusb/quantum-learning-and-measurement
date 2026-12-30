import BlockSingle
import BlockBellTest

/-!
# The independent-input experiment is a legal single-use test

The construction works for every previous turn sequence, final dimensions
and finite POVM. It opens one specimen and acts solely on its tester wires
between port calls.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P M N A T C R : Type u}
  [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype R] [DecidableEq R]
  {Ω : Type v} {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ} {E : Finset Ω} {r k : ℕ}
  {root : Stage P PUnit.{u+1}} {openNow : Pending P M} {ρ : Mat (B × P) → Mat (M × R)}

namespace PortTree

omit [Nonempty T] in
theorem bell_step {rest : Stage P ((T × A) × C)}
    (next : PortTree root r p c (.push rest .empty) k E (fun _ => stored ((T × A) × C))) :
    PortTree root r p c (.push (.more A C rest) .empty) k E (fun _ => stored T) := by
  apply supply (A := A)
  apply earlier
  apply local_route (Equiv.prodComm C (T × A))
  simpa only [stored_turn] using next

theorem bell_sequence (pre : Earlier T) (rest : Stage P T)
    (next : PortTree root r p c (.push rest .empty) k E (fun _ => stored T)) :
    PortTree root r p c (.push (pre.prepend rest) .empty) k E
      (fun _ => stored PUnit.{u+1}) := by
  induction pre with
  | nil => exact next
  | turn prev A C ih =>
    rw [Earlier.prepend]
    exact ih _ (bell_step next)

end PortTree

variable [Fintype Ω]

/-- Probability of this concrete finite measurement. -/
def choiReadout (F : Ω → Mat (B × P)) (X : Mat (B × P)) (y : Ω) : ℝ :=
  Lower.pair (F y) (normalized X)

/-- Realization in the exact port-tree semantics. -/
theorem Earlier.choi_experiment (pre : Earlier T) (F : Ω → Mat (B × T × A))
    (hp : ∀ y, 0 ≤ F y) (ht : ∑ y, F y = 1) :
    PortTree (pre.start A) 1 (choiReadout F) (fun _ => 1) .empty 0 univ
      (fun _ => bell PUnit.{u+1}) := by
  apply PortTree.fresh (by simp [Pending.count])
  have hstart : route (startRegister PUnit.{u+1} PUnit.{u+1}) (bell PUnit.{u+1}) =
      stored PUnit.{u+1} := by
    ext ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
    rfl
  simp_rw [hstart]
  apply PortTree.bell_sequence pre (.last A (Equiv.refl _))
  apply PortTree.supply (A := A)
  apply PortTree.last
  simp_rw [stored_last]
  refine .finish F (fun y _ => hp y) ht (fun _ _ => rfl) ?_
  intro y _ X _
  rw [single_trace]
  rfl

end Last

#print axioms Last.PortTree.bell_sequence
#print axioms Last.Earlier.choi_experiment

end QuantumLearning.Block

