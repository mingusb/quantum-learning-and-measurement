import CertFiniteProject

/-!
# The exact Bell test for every unitary qubit alternative
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

theorem ideal_unitary (D : Type) [Fintype D] [DecidableEq D] :
    (1:Mat D)ᴴ * 1 = 1 := by rw [conjTranspose_one,Matrix.one_mul]

theorem square_trace [Nonempty D] (ha : Aᴴ*A=1) (hx : Xᴴ*X=1) :
    ((bell A-bell X)*(bell A-bell X)).trace.re = 2*(1-transition A X) := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,bell_idem ha,bell_idem hx,
      trace_sub,trace_sub,trace_sub,bell_trace ha,bell_trace hx,bell_overlap,bell_overlap,
      transfer_symm A X]
  simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re]
  ring

theorem lower_radius [Nonempty D] (ha : Aᴴ*A=1)
    (hs : 0 ≤ 1-transition A 1) :
    Real.sqrt (1-transition A 1) ≤ echoHalfDiamond (choiOp A) (choiOp 1) := by
  have hx := ideal_unitary D
  have hh := difference_cube (bell_idem ha) (bell_idem hx) (bell_sandwich A 1)
    ((bell_sandwich 1 A).trans (by rw [transfer_symm A]))
  have ht : traceNorm (bell (1:Mat D)) ≤ 1 := by
    rw [QuantumLearning.Block.Lower.traceNorm,CFC.abs_of_nonneg (bell (1:Mat D))
      (bell_psd (1:Mat D)).nonneg,bell_trace hx,Complex.one_re]
  have hu := echoHalfDiamond_bound (choiOp A) (choiOp 1) ht
  rw [receive_bell,receive_bell] at hu
  exact le_trans (sharp_trace ((bell_psd A).isHermitian.sub (bell_psd 1).isHermitian)
    hs (by rw [Complex.ofReal_sub,Complex.ofReal_one]; exact hh) (square_trace ha hx)) hu

theorem qubit_exact (hd : Fintype.card D = 2) (ha : Aᴴ*A=1) :
    (bell A * bell 1).trace.re = 1 - echoHalfDiamond (choiOp A) (choiOp 1)^2 := by
  let : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have he : ‖center A‖ ^ 2 = 1 - transition A 1 := by
    rw [center_radius hd ha,transfer_symm 1 A,transition,conjTranspose_one,Matrix.one_mul,hd,Nat.cast_ofNat]
  have hl := lower_radius ha (he ▸ sq_nonneg ‖center A‖)
  rw [← he,Real.sqrt_sq (norm_nonneg _)] at hl
  have hu := scalar_bound ha (A.trace/2)
  have hq := le_antisymm hu hl
  rw [bell_overlap,Complex.ofReal_re,hq,← show center A = A-(A.trace/2) • 1 from rfl,he,sub_sub_cancel]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.ideal_unitary
#print axioms Phase.Certification.Finite.square_trace
#print axioms Phase.Certification.Finite.lower_radius
#print axioms Phase.Certification.Finite.qubit_exact

