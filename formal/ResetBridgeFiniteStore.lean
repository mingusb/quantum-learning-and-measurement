import ResetBridgeFiniteDistance
import BlockTradeoffLaw
import BlockMeasuredBell
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
open MeasureTheory Block.Learn
variable {I M D T' P G : Type} [Fintype M] [DecidableEq M]
  [Fintype D] [DecidableEq D] [Fintype T'] [DecidableEq T'] [Nonempty T']
  [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] [Nonempty G]
  [MeasurableSpace I] {root : Stage P PUnit} {pending : Pending P M}
  {ρ : Mat (B × P) → Mat (M × D)}
  {q : Source B P → Set I → ℝ} {t : ℕ}

omit [Nonempty B] [Nonempty T] in
theorem storeStep (Y : Mat (B × P) → Mat D) {rest : Stage P ((T × A) × G)}
    (next : Interaction root R (.push rest .empty) k n (fun X => stocked ((T × A) × G) (Y X)) q) :
    Interaction root R (.push (.more A G rest) .empty) k n (fun X => stocked T (Y X)) q := by
  apply Interaction.supply (A := A)
  apply Interaction.earlier
  apply Interaction.local_route (rotateTurn T A G D)
  simpa only [stocked_turn] using next

omit [Nonempty B] in
theorem storeSequence (Y : Mat (B × P) → Mat D) (pre : Earlier T) (rest : Stage P T)
    (next : Interaction root R (.push rest .empty) k n (fun X => stocked T (Y X)) q) :
    Interaction root R (.push (pre.prepend rest) .empty) k n (fun X => stocked PUnit (Y X)) q := by
  induction pre with
  | nil => exact next
  | turn prev A G ih =>
    rw [Earlier.prepend]
    exact ih _ (storeStep Y next)

omit [Nonempty B] in
theorem storeOne (Y : Mat (B × T × A) → Mat D) (pre : Earlier T)
    {q : Source B (T × A) → Set I → ℝ} (hk : k < R)
    (next : Interaction (pre.start A) R .empty (k + 1) n
      (fun X => onRight PUnit (normalized X ⊗ₖ Y X)) q) :
    Interaction (pre.start A) R .empty k (n + 1) (fun X => onRight PUnit (Y X)) q := by
  apply Interaction.fresh (by simpa only [Pending.count, add_zero] using hk)
  apply Interaction.local_route (Equiv.punitProd.{0,0} D).symm
  simp_rw [stocked_begin]
  apply storeSequence Y pre (.last A (Equiv.refl _))
  apply Interaction.supply (A := A)
  apply Interaction.last
  apply Interaction.local_route (rotateLast T A B D)
  simpa only [stocked_last] using next

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.storeStep
#print axioms QuantumLearning.Reset.FinitePorts.storeSequence
#print axioms QuantumLearning.Reset.FinitePorts.storeOne
