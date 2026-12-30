import ResetBridgeOutputStateComparison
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

def channelValue (m k : ℕ) (δ : ℝ) (U : Mat n) (T : Mat n → Mat (b × a)) :=
  ⨅ S : Simulator n a b, ⨆ V : {V // Around U δ V},
    distance (many k (S.install m U V.val)) (many k (T V.val))

def factors (K : Matrix (b × h) (Slots m n × a) ℂ) (i : h) :
    Matrix (b × a) (Slots m n) ℂ :=
  Matrix.of fun x j => K (x.1,i) (j,x.2)

def channelTest (K : Matrix (b × h) (Slots m n × a) ℂ) :=
  Slot.applyK (factors K)

omit [DecidableEq h] in
theorem channel_test (ht : ChannelTest K) :
    Slot.Experiment (channelTest K) ∧ Slot.original (channelTest K) = Radius.output K :=
  ⟨(Slot.test_iff (factors K)).mp ht,(funext (Slot.memory_output (factors K))).symm⟩

theorem channel_identity (m k : ℕ) (δ : ℝ) :
    channelComparison m k δ = channelRisk m k δ := by
  unfold channelComparison channelRisk comparison
  apply same_costs
  · intro e
    obtain ⟨P,hp⟩ := Slot.kraus e.experiment.complete.positive
    have ht := e.experiment
    rw [hp] at ht
    let t : ChannelTask m :=
      { D := e.D, A := e.A, B := e.B, ι := Slots m e.D × e.B × e.A
        U := e.U, unitary := e.unitary
        K := Slot.memory P, experiment := (Slot.test_iff P).mpr ht }
    refine ⟨t,?_⟩
    exact congrArg (channelValue m k δ e.U) ((congrArg Slot.original hp).trans
      (funext (Slot.memory_output P)).symm)
  intro t
  obtain ⟨ht,he⟩ := channel_test t.experiment
  let e : ChannelCase m :=
    { D := t.D, A := t.A, B := t.B, U := t.U, unitary := t.unitary
      F := channelTest t.K, experiment := ht }
  exact ⟨e,congrArg (channelValue m k δ t.U) he.symm⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.channel_test
#print axioms QuantumLearning.Reset.Output.channel_identity
