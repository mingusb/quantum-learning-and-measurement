import ResetBridgeOutputSlotCases
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open _root_.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Phase.Metrology

def stateValue (m k : ℕ) (δ : ℝ) (U : Mat n) (T : Mat n → Mat b) :=
  ⨅ S : Simulator n Unit b, ⨆ V : {V // Around U δ V},
    traceNorm (copies k (source (S.install m U V.val)) - copies k (T V.val)) / 2

def stateTest (K : Matrix (b × h) (Slots m n) ℂ) :=
  Slot.applyK (Radius.split K)

omit [DecidableEq b] [DecidableEq h] in
theorem state_test {K : Matrix (b × h) (Slots m n) ℂ}
    (ht : JointTester (fun _ : Unit => Kᴴ * K)) :
    Slot.StateExperiment (stateTest K) ∧ Slot.original (stateTest K) = state K :=
  ⟨(Slot.state_test_iff (Radius.split K)).mp ht,(funext (Slot.stack_state (Radius.split K))).symm⟩

theorem state_identity (m k : ℕ) (δ : ℝ) :
    stateComparison m k δ = stateRisk m k δ := by
  unfold stateComparison stateRisk comparison
  apply same_costs
  · intro e
    obtain ⟨P,hp⟩ := Slot.kraus e.experiment.complete.positive
    have ht := e.experiment
    rw [hp] at ht
    let t : StateTask m :=
      { D := e.D, B := e.B, ι := Slots m e.D × e.B
        U := e.U, unitary := e.unitary
        K := channelStack P, experiment := (Slot.state_test_iff P).mpr ht }
    refine ⟨t,?_⟩
    exact congrArg (stateValue m k δ e.U) ((congrArg Slot.original hp).trans
      (funext (Slot.stack_state P)).symm)
  intro t
  obtain ⟨ht,he⟩ := state_test t.experiment
  let e : StateCase m :=
    { D := t.D, B := t.B, U := t.U, unitary := t.unitary
      F := stateTest t.K, experiment := ht }
  exact ⟨e,congrArg (stateValue m k δ t.U) he.symm⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.state_test
#print axioms QuantumLearning.Reset.Output.state_identity
