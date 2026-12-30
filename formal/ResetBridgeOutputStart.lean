import ResetBridgeOutputRelease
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
variable {F : Mat n → Matrix d a ℂ} {R : Paths n a b ω m}

theorem driven_start (hF : Driven n a m F) {L : Matrix a h ℂ} (hl : Lᴴ * L = 1) :
    Driven n h m (fun V => F V * L) := by
  induction hF with
  | @start B _ _ G hu =>
    exact .start (by rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Gᴴ,hu,Matrix.one_mul,hl])
  | change _ hq ih =>
    simpa only [Matrix.mul_assoc] using ih.change hq
  | query _ ih =>
    simpa only [Matrix.mul_assoc] using ih.query

theorem paired_layout {F : Mat Qubit → Matrix (Qubit × h) Qubit ℂ}
    (hF : Driven Qubit Qubit m F) (hm : 0 < m) :
    ∃ (z w : ℕ) (R : Schedule Qubit Qubit Qubit m) (T : Schedule Qubit Unit Qubit m),
      Flexible Qubit Qubit (fun _ => z) R ∧ Flexible Qubit Qubit (fun _ => w) T ∧
      (∀ V, sameGate R V = Radius.reduced (F V)) ∧
      (∀ V, source (sameGate T V) = echoTwoPlus (sameGate R V)) := by
  obtain ⟨z,R,hr,he⟩ := driven_layout hF hm
  obtain ⟨w,T,ht,hf⟩ := driven_layout (driven_start hF (column_isometry plus_unit)) hm
  refine ⟨z,w,R,T,hr,ht,congrFun he,fun V => ?_⟩
  rw [hf,he]
  dsimp only
  rw [column_act,source_reduced,plus_reduction]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.driven_start
#print axioms QuantumLearning.Reset.Output.paired_layout
