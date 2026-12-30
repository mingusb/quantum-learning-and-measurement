import ResetBridgeOutputAdaptiveRadius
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

structure StateCase (m : ℕ) where
  D : Type
  [d : Fintype D]
  [ed : DecidableEq D]
  [nd : Nonempty D]
  B : Type
  [b : Fintype B]
  [eb : DecidableEq B]
  [nb : Nonempty B]
  U : Mat D
  unitary : Uᴴ * U = 1
  F : Operation (Slots m D) B
  experiment : Slot.StateExperiment F

structure ChannelCase (m : ℕ) where
  D : Type
  [d : Fintype D]
  [ed : DecidableEq D]
  [nd : Nonempty D]
  A : Type
  [a : Fintype A]
  [ea : DecidableEq A]
  [na : Nonempty A]
  B : Type
  [b : Fintype B]
  [eb : DecidableEq B]
  [nb : Nonempty B]
  U : Mat D
  unitary : Uᴴ * U = 1
  F : Operation (Slots m D) (B × A)
  experiment : Slot.Experiment F

attribute [instance] StateCase.d StateCase.ed StateCase.nd StateCase.b StateCase.eb StateCase.nb
  ChannelCase.d ChannelCase.ed ChannelCase.nd ChannelCase.a ChannelCase.ea ChannelCase.na
  ChannelCase.b ChannelCase.eb ChannelCase.nb

def StateCase.value (k : ℕ) (δ : ℝ) (e : StateCase m) : ℝ :=
  ⨅ S : Simulator e.D Unit e.B, ⨆ V : {V // Around e.U δ V},
    traceNorm (copies k (source (S.install m e.U V.val)) -
      copies k (Slot.original e.F V.val)) / 2

def ChannelCase.value (k : ℕ) (δ : ℝ) (e : ChannelCase m) : ℝ :=
  ⨅ S : Simulator e.D e.A e.B, ⨆ V : {V // Around e.U δ V},
    distance (many k (S.install m e.U V.val)) (many k (Slot.original e.F V.val))

def stateComparison (m k : ℕ) (δ : ℝ) := ⨆ e : StateCase m, e.value k δ

def channelComparison (m k : ℕ) (δ : ℝ) := ⨆ e : ChannelCase m, e.value k δ

theorem same_costs {I J : Type 1} {f : I → ℝ} {g : J → ℝ}
    (hf : ∀ i, ∃ j, f i = g j) (hg : ∀ j, ∃ i, g j = f i) :
    (⨆ i, f i) = ⨆ j, g j := by
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hf i
    exact ⟨j,hj.symm⟩
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := hg j
  exact ⟨i,hi.symm⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.StateCase.value
#print axioms QuantumLearning.Reset.Output.ChannelCase.value
#print axioms QuantumLearning.Reset.Output.same_costs
