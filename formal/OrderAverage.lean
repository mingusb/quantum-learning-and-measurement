import OrderTransform

/-!
# Symmetrization by positive operations on each effect separately
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

def mirror (F : CM) := (1/2 : ℂ) • (F + reflect F)
def jointAvg (F : CM) := orbit (mirror F)
def lastAvg (F : CM) := (1/2 : ℂ) • (mirror F + exchange (mirror F))

variable {F : CM}

theorem mirror_psd (h : F.PosSemidef) : (mirror F).PosSemidef :=
  (h.add (h.transpose.submatrix flipBits)).smul (by rw [Complex.nonneg_iff]; norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply])

theorem orbit_psd (h : F.PosSemidef) : (orbit F).PosSemidef :=
  ((h.add (h.submatrix turn)).add ((h.submatrix turn).submatrix turn)).smul (by rw [Complex.nonneg_iff]; norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply])

theorem joint_psd (h : F.PosSemidef) : (jointAvg F).PosSemidef := orbit_psd (mirror_psd h)

theorem last_psd (h : F.PosSemidef) : (lastAvg F).PosSemidef :=
  ((mirror_psd h).add ((mirror_psd h).submatrix firstTwo)).smul (by rw [Complex.nonneg_iff]; norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply])

theorem eval_mirror (F : CM) (x y z : ℂ) :
    eval3 (mirror F) x y z = eval3 F x y z := by
  have h := eval_flip F x y z
  unfold eval3 at *
  rw [mirror,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,h, smul_eq_mul]
  ring

theorem eval_joint (F : CM) (x y z : ℂ) :
    eval3 (jointAvg F) x y z =
    (eval3 F x y z + eval3 F y z x + eval3 F z x y)/3 := by
  have h (M N : CM) : eval3 (M+N) x y z = eval3 M x y z + eval3 N x y z := by
    rw [eval3,eval3,eval3,Matrix.add_mul,trace_add]
  have g (M : CM) : eval3 ((1/3 : ℂ) • M) x y z = (1/3)*eval3 M x y z := by
    rw [eval3,eval3,Matrix.smul_mul,trace_smul,smul_eq_mul]
  simp only [jointAvg, orbit, g,h,eval_turn,eval_mirror]
  ring

theorem eval_last (F : CM) (x y z : ℂ) :
    eval3 (lastAvg F) x y z = (eval3 F x y z + eval3 F y x z)/2 := by
  have h (M N : CM) : eval3 ((1/2:ℂ) • (M+N)) x y z =
      (1/2)*(eval3 M x y z + eval3 N x y z) := by
    rw [eval3,eval3,eval3,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,smul_eq_mul]
  rw [lastAvg,h,eval_swap,eval_mirror,eval_mirror]
  ring

theorem normal_joint (h : Normal F) : Normal (jointAvg F) := by
  rw [normal_iff] at h ⊢
  intro x y z hx hy hz
  rw [eval_joint,h _ _ _ hx hy hz,h _ _ _ hy hz hx,h _ _ _ hz hx hy]
  norm_num

theorem normal_last (h : Normal F) : Normal (lastAvg F) := by
  rw [normal_iff] at h ⊢
  intro x y z hx hy hz
  rw [eval_last,h _ _ _ hx hy hz,h _ _ _ hy hx hz]
  norm_num

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.mirror_psd
#print axioms Phase.ThreeCalls.orbit_psd
#print axioms Phase.ThreeCalls.joint_psd
#print axioms Phase.ThreeCalls.last_psd
#print axioms Phase.ThreeCalls.eval_mirror
#print axioms Phase.ThreeCalls.eval_joint
#print axioms Phase.ThreeCalls.eval_last
#print axioms Phase.ThreeCalls.normal_joint
#print axioms Phase.ThreeCalls.normal_last

