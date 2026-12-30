import ResetBridgeFinitePrefix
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
variable {e : history p ≃ B × T × A}

omit [Fintype A] [DecidableEq B] [Nonempty A] [Nonempty B] in
lemma Corresponds.pull (h : Corresponds pre e) {Z : Sq p ℂ} (hz : proc (portSpace p) Z) :
    pre.Deterministic (arrange e.symm Z) := by
  apply (h _).mpr
  rwa [show arrange e (arrange e.symm Z) = Z from reverse e.symm Z]

omit [DecidableEq B] [Nonempty A] [Nonempty B] [DecidableEq T] [Nonempty T] [DecidableEq A] in
lemma pairing (e : history p ≃ B × T × A) (X H : Mat (B × T × A)) :
    rp (arrange e X) (arrange e H) = Block.Lower.pair H X := by
  rw [arrange_rp,rp,Matrix.trace_mul_comm]
  rfl

omit [DecidableEq B] [Nonempty A] [Nonempty B] in
lemma Corresponds.budget (h : Corresponds pre e) (hh : 0 ≤ H) :
    Budget pre H ↔ tester (portSpace p) (arrange e H) := by
  rw [tester_iff ((arrange_pos e H).mpr (Matrix.nonneg_iff_posSemidef.mp hh))]
  constructor
  · intro hb Z hz
    have he := hb _ (h.pull hz)
    rw [← pairing e,show arrange e (arrange e.symm Z) = Z from reverse e.symm Z] at he
    exact he
  · intro hb X hx
    rw [← pairing e]
    exact hb _ ((h X).mp hx)

omit [DecidableEq B] [Nonempty A] [Nonempty B] in
theorem Corresponds.effects (h : Corresponds pre e) (F : Ω → Mat (B × T × A)) :
    Effects pre F ↔ (∀ y, (arrange e (F y)).PosSemidef) ∧
      tester (portSpace p) (∑ y, arrange e (F y)) := by
  rw [Effects,← arrange_sum]
  have he : (∀ y, (arrange e (F y)).PosSemidef) ↔ ∀ y, 0 ≤ F y := by
    simp only [arrange_pos,Matrix.nonneg_iff_posSemidef]
  rw [he]
  exact and_congr_right fun h' => h.budget (Finset.sum_nonneg (fun i _ => h' i))

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.Corresponds.pull
#print axioms QuantumLearning.Reset.FinitePorts.pairing
#print axioms QuantumLearning.Reset.FinitePorts.Corresponds.budget
#print axioms QuantumLearning.Reset.FinitePorts.Corresponds.effects
