import ResetBridgeOutputBlockImage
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
variable {W : Matrix b (Slots m n × a) ℂ}
  {L : Matrix (n × r) a ℂ} {J : Matrix (b × Fin m) (n × r) ℂ}

omit [DecidableEq b] in
theorem vector_rank (hd : Dilation W U L J) (o : n) :
    (vectorStack W U o).rank = Fintype.card r := by
  obtain ⟨Q,hq⟩ := vector_span hd o
  apply le_antisymm
  · rw [vector_factor hd]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  calc
    _ = ((partialRead J o)ᴴ * partialRead J o).rank := by
      rw [partial_isometry hd,Matrix.rank_one]
    _ ≤ (partialRead J o).rank := Matrix.rank_mul_le_right _ _
    _ ≤ _ := by rw [← hq]; exact Matrix.rank_mul_le_left _ _

def direct (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (o : n) :=
  Radius.prepare (vectorStack W U o)

omit [Fintype b] [DecidableEq b] [Fintype a] [DecidableEq a] in
theorem direct_apply (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (o j : n)
    (y : b × Fin m) (x : a) :
    direct W U o (j,y) x = vectorBlock W U o j y x := rfl

theorem direct_action (hd : Dilation W U L J) (o : n) (Z : Mat n) :
    prepared (direct W U o) Z = CombFactor.carry n (partialRead J o) * prepared L Z := by
  rw [direct,prepared,← Radius.prepare_action,vector_factor hd,← carry_mul,
    Matrix.mul_assoc,Radius.prepare_action]
  rfl

theorem direct_embed (hd : Dilation W U L J) (o : n) :
    direct W U o = CombFactor.carry n (partialRead J o) * L := by
  simpa only [prepared,Matrix.one_kronecker_one,Matrix.one_mul] using direct_action hd o 1

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.vector_rank
#print axioms QuantumLearning.Reset.Output.direct_apply
#print axioms QuantumLearning.Reset.Output.direct_action
#print axioms QuantumLearning.Reset.Output.direct_embed
