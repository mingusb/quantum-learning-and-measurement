import StopBridgeWeyl

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

def α : ℂ := (Real.sqrt 2 : ℂ)⁻¹
def β : ℂ := -(α * Complex.I)

theorem αstar : star α = α := by simp [α]
theorem βstar : star β = -β := by simp [β,α,mul_comm]

theorem αsq : α * α = (1/2 : ℂ) := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [α,← mul_inv,h,one_div]

theorem βsq : β * β = -(1/2 : ℂ) := by
  rw [β,neg_mul_neg,mul_mul_mul_comm,αsq,Complex.I_mul_I,mul_neg_one]

def sides (X : Mat n) : Bool → Mat n
  | false => α • (X + Xᴴ)
  | true => β • (X - Xᴴ)

omit [Fintype n] [DecidableEq n] in
theorem sides_hermitian (X : Mat n) (b : Bool) : (sides X b).IsHermitian := by
  show (sides X b)ᴴ = _
  cases b
  · rw [sides,conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,αstar,add_comm]
  rw [sides,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,βstar,
    neg_smul,← smul_neg,neg_sub]

omit [Fintype n] [DecidableEq n] in
theorem sides_hollow {X : Mat n} (hz : ∀ i, X i i = 0) (b : Bool) (i : n) :
    sides X b i i = 0 := by
  cases b <;> simp [sides,hz]

theorem sides_balanced {X : Mat n} (hu : Xᴴ*X=1) :
    ∑ b, sides X b * sides X b = (2 : ℂ) • (1 : Mat n) := by
  have hv := mul_eq_one_comm.mp hu
  rw [Fintype.sum_bool,sides,sides,Matrix.smul_mul,Matrix.mul_smul,smul_smul,βsq,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,αsq]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,hu,hv]
  module

omit [DecidableEq n] in
theorem hs_add_left (X Y Z : Mat n) : hs (X+Y) Z = hs X Z + hs Y Z := by
  rw [hs,hs,hs,conjTranspose_add,Matrix.add_mul,Matrix.trace_add]

omit [DecidableEq n] in
theorem hs_add_right (X Y Z : Mat n) : hs X (Y+Z) = hs X Y + hs X Z := by
  rw [hs,hs,hs,Matrix.mul_add,Matrix.trace_add]

omit [DecidableEq n] in
theorem hs_sub_left (X Y Z : Mat n) : hs (X-Y) Z = hs X Z - hs Y Z := by
  rw [hs,hs,hs,conjTranspose_sub,Matrix.sub_mul,Matrix.trace_sub]

omit [DecidableEq n] in
theorem hs_sub_right (X Y Z : Mat n) : hs X (Y-Z) = hs X Y - hs X Z := by
  rw [hs,hs,hs,Matrix.mul_sub,Matrix.trace_sub]

#print axioms sides_hermitian
#print axioms sides_balanced
end Phase.EchoMemory.Probes
