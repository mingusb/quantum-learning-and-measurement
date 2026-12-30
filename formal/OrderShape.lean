import OrderTrace

/-!
# Two middle orbits and the parity-signed edges of the cube
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

def ends : QMatrix := diagonal ![1,0,0,0,0,0,0,1]
def lone : QMatrix := diagonal ![0,1,0,0,0,0,1,0]
def rest : QMatrix := diagonal ![0,0,1,1,1,1,0,0]

def lower2 : QMatrix := !![0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0;
  1, 0, 0, 0, 0, 0, 0, 0;
  0, -1, 0, 0, 0, 0, 0, 0;
  1, 0, 0, 0, 0, 0, 0, 0;
  0, -1, 0, 0, 0, 0, 0, 0;
  0, 0, -1, 0, -1, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 0]

def lower3 : QMatrix := !![0, 0, 0, 0, 0, 0, 0, 0;
  1, 0, 0, 0, 0, 0, 0, 0;
  1, 0, 0, 0, 0, 0, 0, 0;
  0, -1, -1, 0, 0, 0, 0, 0;
  1, 0, 0, 0, 0, 0, 0, 0;
  0, -1, 0, 0, -1, 0, 0, 0;
  0, 0, -1, 0, -1, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 1, 0]

def edges (all : Bool) := if all then lower3 else lower2

def shape (all : Bool) (a b c : ℝ) (t : ℂ) : CM :=
  (a : ℂ) • toC ends + (b : ℂ) • toC lone + (c : ℂ) • toC rest +
  t • toC (edges all) + conj t • toC (edges all)ᵀ

def qshape (all : Bool) (a b c t : ℚ) : QMatrix :=
  a • ends + b • lone + c • rest + t • edges all + t • (edges all)ᵀ

theorem cast_shape (all : Bool) (a b c t : ℚ) :
    toC (qshape all a b c t) = shape all a b c t := by
  ext i j
  simp [qshape, shape, toC_apply, Matrix.smul_apply]

theorem trace_scaling (z : ℂ) (M G : QMatrix) :
    rp (z • toC M) (toC G) = z.re * (tr8 M G : ℝ) := by
  rw [rp, Matrix.smul_mul, ← toC_mul, trace_smul, smul_eq_mul, tr8_eq]
  have h : (toC (M*G)).trace = ((M*G).trace : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, toC_apply, Rat.cast_sum]
  rw [h, Complex.mul_re,Complex.ratCast_re,Complex.ratCast_im,mul_zero,sub_zero]

def gain (all : Bool) (G : QMatrix) :=
  tr8 (edges all) G + tr8 (edges all)ᵀ G

theorem objective (all : Bool) (a b c : ℝ) (t : ℂ) (G : QMatrix) :
    rp (shape all a b c t) (toC G) =
    a * tr8 ends G + b * tr8 lone G + c * tr8 rest G + t.re * gain all G := by
  have hf (A B : CM) :
      rp (A+B) (toC G) = rp A (toC G) + rp B (toC G) := by
    rw [rp_comm, rp_add, rp_comm (toC G) A, rp_comm (toC G) B]
  simp only [shape, hf, trace_scaling,Complex.ofReal_re,Complex.conj_re, gain,
    Rat.cast_add, mul_add,add_assoc]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.cast_shape
#print axioms Phase.ThreeCalls.trace_scaling
#print axioms Phase.ThreeCalls.objective

