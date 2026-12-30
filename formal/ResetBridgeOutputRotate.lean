import ResetBridgeOutputGenerators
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
variable {g : (Fin p → ℝ) → Mat a} {B : Axis p → Mat a}
  {H : Fin p → Mat n} {G : Fin p → Mat a} {U : Mat n} {V : Mat a}

def rotate (L : Action n a b ι) (U : Mat n) : Action n a b ι :=
  fun i => {
    toFun V := L i (V * U)
    map_add' X Y := by rw [Matrix.add_mul,map_add]
    map_smul' c X := by rw [Matrix.smul_mul,map_smul]; rfl }

omit [DecidableEq b] in
theorem rotate_stage {L : Action n a b ι} (hl : Stage L) (hu : Uᴴ * U = 1) :
    Stage (rotate L U) := by
  intro ξ _ Z c hz
  apply hl (fun i => Z i * U) c
  simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (Z _)ᴴ]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,hz,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,hu]

def shifted (R : Paths n a b ω m) (U : Mat n) : Paths n a b ω m :=
  fun Q => R (fun j => Q j * U)

omit [DecidableEq b] in
theorem Layout.shifted (hr : Layout n b cap R) (hu : Uᴴ * U = 1) :
    Layout n b cap (shifted R U) := by
  induction hr with
  | finish hL => exact .finish (rotate_stage hL hu)
  | step hd hL _ ih => exact .step hd (rotate_stage hL hu) ih

omit [Fintype b] [DecidableEq b] [Fintype a] [DecidableEq a] [Fintype ω] in
theorem center_right (hf : Sensor f A) (R : Paths n a b ω m) (θ : Fin p → ℝ) :
    shifted R (f 0) (fun _ => center f θ) = R (fun _ => f θ) := by
  simp only [shifted,center,Matrix.mul_assoc,hf.unitary,Matrix.mul_one]

omit [Fintype b] [DecidableEq b] [Fintype a] [DecidableEq a] [Fintype ω] [DecidableEq n] in
theorem center_left (R : Paths n a b ω m) (θ : Fin p → ℝ) :
    shifted R (f 0)ᴴ (fun _ => f θ) = R (fun _ => center f θ) := rfl

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.rotate_stage
#print axioms QuantumLearning.Reset.Output.Layout.shifted
#print axioms QuantumLearning.Reset.Output.center_right
#print axioms QuantumLearning.Reset.Output.center_left
