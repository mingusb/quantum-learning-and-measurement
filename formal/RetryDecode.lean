import RetryWeights

/-! # A common linear decoder for the two-call outputs

All four columns use the same map. Represent a matrix with constant off-diagonal
entries by its coefficients in the basis consisting of I and the all-ones matrix.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

def J : Table := Matrix.of fun _ _ => 1
def lin (p q : ℝ) : Table := (p:ℂ) • (1:Table) + (q:ℂ) • J

lemma J_star : Jᴴ = J := by ext; simp [J]
lemma J_sq : J * J = (4:ℂ) • J := by
  ext
  simp [J,Matrix.mul_apply,Label]

lemma lin_star (p q : ℝ) : (lin p q)ᴴ = lin p q := by
  simp [lin,conjTranspose_smul,J_star]

lemma lin_entry (p q : ℝ) (i j : Label) :
    lin p q i j = if i=j then ((p+q:ℝ):ℂ) else (q:ℂ) := by
  simp [lin,Matrix.add_apply,Matrix.smul_apply,J,Matrix.one_apply]
  split <;> simp

lemma lin_mul (p q r s : ℝ) :
    lin p q * lin r s = lin (p*r) (p*s+q*r+4*q*s) := by
  simp only [lin,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,J_sq,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
  push_cast
  ring

lemma lin_scale (t p q : ℝ) : (t:ℂ) • lin p q = lin (t*p) (t*q) := by
  simp only [lin,smul_add,smul_smul,Complex.ofReal_mul]

lemma lin_one : lin 1 0 = 1 := by simp [lin]

lemma gram_lin (u : ℝ) : gram u = lin (1-u) u := by
  ext i j
  rw [lin_entry,gram,of_apply]
  split <;> simp

def undo : Table := lin (1/(1-x)) (-x/((1-x)*(1+3*x)))
def decode : Matrix Label Port ℂ := undo * postᴴ

lemma undo_gram : undo * gram x = 1 := by
  rw [undo,gram_lin,lin_mul]
  have hx : 0 < 1-x := sub_pos.mpr x_lt_one
  rw [show 1/(1-x)*(1-x) = 1 by field_simp]
  rw [show 1/(1-x)*x + -x/((1-x)*(1+3*x))*(1-x) +
      4*(-x/((1-x)*(1+3*x)))*x = 0 by rw [x_exact]; norm_num, lin_one]

theorem decode_post : decode * post = 1 := by
  rw [decode,Matrix.mul_assoc,gram_post,undo_gram]

def proj : Matrix Port Port ℂ := post * decode

theorem proj_star : projᴴ = proj := by
  simp only [proj,decode,conjTranspose_mul,conjTranspose_conjTranspose,undo,lin_star,
    Matrix.mul_assoc]

theorem proj_sq : proj * proj = proj := by
  rw [proj,← Matrix.mul_assoc,Matrix.mul_assoc post decode post,decode_post,Matrix.mul_one]

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.decode_post
#print axioms QuantumLearning.GateTetra.Retry.proj_star
#print axioms QuantumLearning.GateTetra.Retry.proj_sq
