import CertFiniteAllInputs

/-!
# Normalized trace subtraction and the exact Bell rejection for arbitrary noise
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

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

def meanTrace (A : Mat D) := A.trace / (Fintype.card D : ℂ)
def accepts (C : Mat (D × D)) := rp (bell 1) (echoAmplified C (bell 1))

theorem bell_all (K : κ → Mat D) :
    accepts (∑ j,choiOp (K j)) = ∑ j, ‖meanTrace (K j)‖^2 := by
  rw [accepts,receive_bell,Finset.smul_sum,rp_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (bell 1 * bell (K i)).trace.re = _
  rw [bell_overlap,Complex.ofReal_re,transition,conjTranspose_one,Matrix.one_mul,meanTrace]

theorem bell_target [Nonempty D] :
    accepts (choiOp (1:Mat D)) = 1 := by
  rw [accepts,ideal_apply,rp,bell_idem (ideal_unitary D),bell_trace (ideal_unitary D),
    Complex.one_re]

theorem loss_single [Nonempty D] (A : Mat D) :
    ((A-meanTrace A • 1)ᴴ*(A-meanTrace A • 1)).trace.re =
        (Aᴴ*A).trace.re - Fintype.card D * ‖meanTrace A‖^2 := by
  have h : A.trace = Fintype.card D * meanTrace A := by
    rw [meanTrace,mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  have he : ((A-meanTrace A • 1)ᴴ*(A-meanTrace A • 1)).trace =
      (Aᴴ*A).trace - ↑(Fintype.card D) * (‖meanTrace A‖^2 : ℝ) := by
    simp only [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
      trace_sub,trace_smul,trace_conjTranspose,trace_one,smul_eq_mul]
    rw [h,Complex.ofReal_pow,← Complex.conj_mul']
    simp only [Complex.star_def,map_mul,map_natCast]
    ring
  rw [he,Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.bell_all
#print axioms Phase.Certification.Finite.bell_target
#print axioms Phase.Certification.Finite.loss_single

