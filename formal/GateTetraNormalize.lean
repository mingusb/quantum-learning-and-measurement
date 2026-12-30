import GateTetraTrace

/-!
# Normalization for every pair of independent channels
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

lemma w_expansion :
    W = (Z:ℂ)⁻¹ • ((V:ℂ) • ((3:ℂ) •
    (lift (ofInt N) + flip (lift (ofInt N))) + 1) + (R:ℂ) • (1:Mat Space)) := by
  ext i j
  simp only [W,of_apply,w,h,extend,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply,flip,submatrix_apply,
    Equiv.prodComm_apply,lift,ofInt,Prod.fst_swap,Prod.snd_swap,apply_ite (Int.cast (R:=ℂ)),
    Int.cast_one,Int.cast_zero,div_eq_mul_inv]
  split_ifs <;> ring

theorem normalized_W {X Y : Mat Port} (hx : Channel X) (hy : Channel Y) :
    (W * (X ⊗ₖ Y)).trace = 1 := by
  rw [w_expansion]
  simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,
    trace_add,flip_trace,test_trace hx hy,test_trace hy hx,trace_kronecker,
    trace_channel hx, trace_channel hy]
  norm_num [V,R,Z]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.w_expansion
#print axioms QuantumLearning.GateTetra.normalized_W

