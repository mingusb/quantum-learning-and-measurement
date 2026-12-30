import ResetBridgeOutputPrepared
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
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}

omit [DecidableEq d] [Fintype a] in
theorem pack (j : a ↪ d) : ∃ U : Matrix d a ℂ, Uᴴ * U = 1 := by
  classical
  let U := Matrix.of fun z x => if z = j x then (1:ℂ) else 0
  refine ⟨U,?_⟩
  ext x y
  simp [U,Matrix.mul_apply,Matrix.one_apply,j.injective.eq_iff,eq_comm]

def unpack (x : a) (U : Matrix d a ℂ) : Option d → Matrix a d ℂ :=
  channelDecoder x Uᴴ (1 - U*Uᴴ)

theorem unpack_complete {U : Matrix d a ℂ} (hu : Uᴴ * U = 1) (x : a) :
    ∑ i, (unpack x U i)ᴴ * unpack x U i = 1 := by
  apply channelDecoder_complete
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc U Uᴴ,
    ← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,sub_self,sub_zero,add_sub_cancel]

theorem unpack_zero {U : Matrix d a ℂ} (hu : Uᴴ * U = 1) (x : a) (i : d) :
    unpack x U (some i) * U = 0 := by
  have he : (1 - U*Uᴴ) * U = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hu,
    Matrix.mul_one,sub_self]
  ext y z
  by_cases hy : y = x
  · simpa only [unpack,channelDecoder,channelResetRow,Matrix.mul_apply,of_apply,hy,ite_true,
      Matrix.zero_apply] using Matrix.ext_iff.mpr he i z
  simp [unpack,channelDecoder,channelResetRow,Matrix.mul_apply,hy]

theorem unpack_inverse {U : Matrix d a ℂ} (hu : Uᴴ * U = 1) (x : a) (X : Mat a) :
    channelMap (unpack x U) (U * X * Uᴴ) = X := by
  rw [channelMap,Fintype.sum_option]
  have h (i : Option d) : unpack x U i * (U * X * Uᴴ) * (unpack x U i)ᴴ =
      (unpack x U i * U) * X * (unpack x U i * U)ᴴ := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp only [h,unpack_zero hu,Matrix.zero_mul,Finset.sum_const_zero,add_zero]
  change Uᴴ * U * X * (Uᴴ * U)ᴴ = X
  rw [hu,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.pack
#print axioms QuantumLearning.Reset.Output.unpack_complete
#print axioms QuantumLearning.Reset.Output.unpack_zero
#print axioms QuantumLearning.Reset.Output.unpack_inverse
