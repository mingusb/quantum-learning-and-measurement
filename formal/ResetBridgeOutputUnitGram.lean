import ResetBridgeOutputCoherent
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

def vectorBlock (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (o j : n) :=
  coherent W U (Matrix.single o j 1)

theorem matrix_unit_gram (ht : ChannelTest W) (hm : 0 < m) (hu : Uᴴ * U = 1)
    (o i j l k : n) :
    matrixMean (fun t => (insertion W U (Matrix.single i j 1) t)ᴴ *
      insertion W U (Matrix.single l k 1) t) =
      if i = l then (vectorBlock W U o j)ᴴ * vectorBlock W U o k else 0 := by
  obtain ⟨r,L,J,_,_,hd⟩ := average_dilation hm ht hu
  rw [← coherent_mul,vectorBlock,vectorBlock,coherent_gram hd,coherent_gram hd,
    conjTranspose_single,conjTranspose_single,star_one,single_mul_single_same]
  split
  · subst l
    rw [single_mul_single_same]
  · rename_i hi
    rw [single_mul_single_of_ne _ _ _ _ hi]
    simp

theorem insertion_average (hd : Dilation W U L J) (Z : Mat n) :
    selection J * prepared L Z = matrixMean (insertion W U Z) := by
  rw [selection,Matrix.mul_assoc,hd.literal,average_projection]
  rfl

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.matrix_unit_gram
#print axioms QuantumLearning.Reset.Output.insertion_average
