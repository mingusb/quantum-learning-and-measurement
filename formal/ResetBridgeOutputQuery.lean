import ResetBridgeOutputApply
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

def query (L : Matrix (n × r) a ℂ) (P : ι → Matrix b (n × r) ℂ) : Action n a b ι :=
  fun i => {
    toFun V := P i * ((V ⊗ₖ (1:Mat r)) * L)
    map_add' X Y := by rw [add_kronecker,Matrix.add_mul,Matrix.mul_add]
    map_smul' c X := by rw [smul_kronecker,Matrix.smul_mul,Matrix.mul_smul]; rfl }

omit [DecidableEq b] in
theorem query_stage {L : Matrix (n × r) a ℂ} {P : ι → Matrix b (n × r) ℂ}
    (hl : Lᴴ * L = 1) (hp : ∑ i, (P i)ᴴ * P i = 1) : Stage (query L P) := by
  intro κ _ Z c hz
  let X i := (Z i ⊗ₖ (1:Mat r)) * L
  have ht : ∑ i, (X i)ᴴ * X i = c • (1:Mat a) := by
    rw [← hl]
    exact sum_through L _ (fresh_slot_balance hz)
  refine Eq.trans ?_ ht
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (sum_through (X i) P (c := 1) (by rw [one_smul,hp])).trans (one_smul _ _)

omit [DecidableEq n] [DecidableEq a] [DecidableEq b] [Fintype b] in
theorem query_map (L : Matrix (n × r) a ℂ) (P : ι → Matrix b (n × r) ℂ)
    (V : Mat n) (X : Mat a) :
    channelMap (fun i => query L P i V) X =
      channelMap P ((V ⊗ₖ (1:Mat r)) * (L * X * Lᴴ) * (V ⊗ₖ (1:Mat r))ᴴ) := by
  simp only [channelMap,query,LinearMap.coe_mk,AddHom.coe_mk,conjTranspose_mul,
    Matrix.mul_assoc]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.query_stage
#print axioms QuantumLearning.Reset.Output.query_map
