import ResetBridgeOutputRunLimits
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

def insertion (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (X : Mat n)
    (i : Fin m) := probes W (Function.update (fun _ => U) i X)

def coherent (W : Matrix b (Slots m n × a) ℂ) (U X : Mat n) :=
  superpose (insertion W U X)

omit [DecidableEq n] [DecidableEq a] [Fintype a] [DecidableEq b] in
theorem coherent_mul (W : Matrix b (Slots m n × a) ℂ) (U X Y : Mat n) :
    (coherent W U X)ᴴ * coherent W U Y =
      matrixMean (fun i => (insertion W U X i)ᴴ * insertion W U Y i) := by
  rw [coherent,coherent,superpose,superpose,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,balanced_sq,matrixMean]
  congr 1
  ext i j
  simp only [channelStack,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq b] in
theorem coherent_gram (hd : Dilation W U L J) (X Y : Mat n) :
    (coherent W U X)ᴴ * coherent W U Y =
      Lᴴ * ((Xᴴ * Y) ⊗ₖ (1 : Mat r)) * L := by
  have h (V) : coherent W U V = J * prepared L V := (hd.literal V).symm
  rw [h,h,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ,hd.readout,Matrix.one_mul,
    prepared,prepared,conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,
    Matrix.mul_assoc,← Matrix.mul_assoc _ _ L,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_assoc]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.coherent_mul
#print axioms QuantumLearning.Reset.Output.coherent_gram
