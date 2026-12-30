import GateTetraOptimal

/-! # A state retained for one last call

The two-call output is `post` from the sequential optimum theorem. The third
call acts on the first qutrit of the retained state. All transpositions here
are changes of the stored columns, independent of the unknown label.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

abbrev Table := Matrix Label Label ℂ
abbrev Bundle := Matrix Port Label ℂ

def block (A : Bundle) (g : Label) : Matrix D D ℂ :=
  Matrix.of fun i j => A (i,j) g

def swap : Port ≃ Port := Equiv.prodComm D D

def v : ℝ := 1/2 - a*(a/c)
def h : ℝ := a/c + a*v
def retained : Bundle := (col h v).submatrix swap id

lemma col_block (r s : ℝ) (g : Label) :
    block (col r s) g = (f:ℂ) •
      (((r-a*s:ℝ):ℂ) • (1 : Matrix D D ℂ) + (s:ℂ) • gate g) := by
  ext i j
  simp only [block,col,of_apply,centered,u,dI,Matrix.smul_apply,smul_eq_mul,
    Matrix.add_apply,Matrix.one_apply,gate,Complex.ofReal_sub,Complex.ofReal_mul,a]
  split <;> norm_num <;> left <;> ring

lemma gate_real (g : Label) : (gate g)ᵀ = (gate g)ᴴ := by
  ext i j
  simp [gate]

lemma retained_block (g : Label) :
    block retained g = (f:ℂ) •
      (((a/c:ℝ):ℂ) • (1 : Matrix D D ℂ) + (v:ℂ) • (gate g)ᴴ) := by
  change (block (col h v) g)ᵀ = _
  rw [col_block, show h-a*v = a/c by unfold h; ring]
  rw [transpose_smul,transpose_add,transpose_smul,transpose_one,transpose_smul,gate_real]

/-- A single application of the same unknown gate gives the old orthonormal frame. -/
theorem third_call (g : Label) :
    gate g * block retained g = block frame g := by
  have hu : gate g * (gate g)ᴴ = 1 := mul_eq_one_comm.mp (gate_valid g)
  rw [retained_block,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,hu,add_comm,frame,col_block]
  rfl

def gram (x : ℝ) : Table := Matrix.of fun g k => if g=k then 1 else (x:ℂ)

def x : ℝ := (4*b^2-1)/3
def y : ℝ := (4*h^2-1)/3

lemma isotropic (r s : ℝ) (hn : r^2 + s^2*(1-a^2) = 1) :
    (col r s)ᴴ * col r s = gram ((4*r^2-1)/3) := by
  ext g k
  rw [column_inner,gram,of_apply]
  split
  · rw [show r*r+s*s*(3*(1-a^2))/3 = 1 by linarith,Complex.ofReal_one]
  congr 1
  linarith

theorem gram_post : postᴴ * post = gram x := by
  rw [post,output]
  exact isotropic b (2*a) (by unfold b; ring)

lemma retained_norm : h^2 + v^2*(1-a^2) = 1 := by
  unfold h v
  linear_combination angle_ratio

theorem gram_retained : retainedᴴ * retained = gram y := by
  rw [retained,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  exact isotropic h v retained_norm

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.third_call
#print axioms QuantumLearning.GateTetra.Retry.gram_post
#print axioms QuantumLearning.GateTetra.Retry.gram_retained
