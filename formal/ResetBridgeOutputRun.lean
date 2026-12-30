import ResetBridgeOutputCommonCircuit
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

structure StateRun (m : ℕ) where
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
  cap : ℕ → ℕ
  R : Schedule D Unit B m
  experiment : Flexible D B cap R

structure ChannelRun (m : ℕ) where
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
  cap : ℕ → ℕ
  R : Schedule D A B m
  experiment : Flexible D B cap R

attribute [instance] StateRun.d StateRun.ed StateRun.nd StateRun.b StateRun.eb StateRun.nb
  ChannelRun.d ChannelRun.ed ChannelRun.nd ChannelRun.a ChannelRun.ea ChannelRun.na
  ChannelRun.b ChannelRun.eb ChannelRun.nb


def stateRun (m k : ℕ) (δ : ℝ) : ℝ :=
  comparison (P := fun e : StateRun m => Simulator e.D Unit e.B)
    (Z := fun e => {V // Around e.U δ V})
    (fun e S V => traceNorm (copies k (source (S.install m e.U V.val)) -
      copies k (source (sameGate e.R V.val))) / 2)

def channelRun (m k : ℕ) (δ : ℝ) : ℝ :=
  comparison (P := fun e : ChannelRun m => Simulator e.D e.A e.B)
    (Z := fun e => {V // Around e.U δ V})
    (fun e S V => distance (many k (S.install m e.U V.val)) (many k (sameGate e.R V.val)))

theorem Flexible.valid [Nonempty n] [Nonempty a] {cap : ℕ → ℕ} {R : Schedule n a b m}
    (hr : Flexible n b cap R) (hv : Vᴴ * V = 1) : Valid (sameGate R V) := by
  obtain ⟨F,hf,he⟩ := hr.broad.slots
  rw [← he]
  exact original_valid hf hv

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Flexible.valid
