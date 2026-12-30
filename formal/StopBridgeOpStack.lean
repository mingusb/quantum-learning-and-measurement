import StopBridgeOpPost
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

variable {B : r → Matrix (b × e) (Slots m n × a) ℂ}

def stack (B : r → Matrix (b × e) s ℂ) : Matrix (b × e × r) s ℂ :=
  Matrix.of fun w x => B w.2.2 (w.1,w.2.1) x

omit [DecidableEq b] [DecidableEq e] [DecidableEq r] [Fintype s] [DecidableEq s] in
theorem stack_gram (B : r → Matrix (b × e) s ℂ) :
    (stack B)ᴴ * stack B = ∑ i, (B i)ᴴ * B i := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,stack,Matrix.of_apply,
    Fintype.sum_prod_type]
  conv_rhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]

omit [DecidableEq a] [DecidableEq n] [DecidableEq b] [DecidableEq e] [DecidableEq r]
  [Fintype b] [Fintype n] [Fintype e] [Fintype r] in
theorem stack_slice (x : Ket a) : channelSlice (stack B) x = stack (fun i =>
    channelSlice (B i) x) := rfl

omit [DecidableEq a] [DecidableEq b] [DecidableEq e] [DecidableEq r] in
theorem Normal.stacked (hb : Normal B) : ChannelTest (stack B) := by
  intro x hx
  refine ⟨fun _ => posSemidef_conjTranspose_mul_self _,fun C hc => ?_⟩
  rw [Fintype.sum_unique,stack_slice,stack_gram,Matrix.sum_mul,Matrix.trace_sum]
  exact hb x hx C hc

omit [DecidableEq a] [Fintype a] [DecidableEq n] [DecidableEq b] [DecidableEq e]
  [DecidableEq r] [Fintype b] [Fintype e] [Fintype r] in
theorem stack_output (V : Mat n) :
    channelOutput (stack B) V = stack (fun i => channelOutput (B i) V) := rfl

omit [DecidableEq a] [DecidableEq b] [DecidableEq e] [DecidableEq r] [Fintype b] in
theorem stack_cross (Y : r → Matrix (b × e) a ℂ) :
    cross (stack Y) (stack Y) = ∑ i, cross (Y i) (Y i) := by
  ext X i j
  simp only [cross_apply,omitEnv_apply,stack,Matrix.of_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,LinearMap.sum_apply,Matrix.sum_apply]
  rw [sum_comm]

omit [DecidableEq a] [DecidableEq n] [DecidableEq b] [DecidableEq e] [DecidableEq r]
  [Fintype b] in
theorem stack_wires (V : Mat n) (X : Mat a) :
    returned (stack B) V X = omitEnv (wires B V X) := by
  rw [returned,stack_output,stack_cross,LinearMap.sum_apply,wires,map_sum]
  rfl

omit [DecidableEq a] [DecidableEq n] [DecidableEq b] [DecidableEq e] [DecidableEq r]
  [Fintype b] in
theorem stack_returned (V : Mat n) :
    returned (stack B) V = ∑ i, returned (B i) V := by
  rw [returned,stack_output,stack_cross]
  rfl

#print axioms Normal.stacked
#print axioms stack_wires
#print axioms stack_returned
end Phase.Operations
