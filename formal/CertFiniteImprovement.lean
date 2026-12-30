import CertFiniteBaseline

/-!
# A sharper one-call certification constant for arbitrary noise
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

variable [Nonempty D] {C : Mat (D × D)}

theorem arbitrary_noise (hc : Channel C) :
    echoHalfDiamond C (choiOp 1)^2 ≤ (Fintype.card D : ℝ) * (1-accepts C) := by
  obtain ⟨K,hk,he⟩ := unitAmp_choi_decomposition hc
  refine (arbitrary_centers hc K hk he (meanTrace ∘ K)).trans_eq ?_
  simp only [Function.comp_apply,loss_single,Finset.sum_sub_distrib,← Complex.re_sum,
    ← Matrix.trace_sum,hk,trace_one,Complex.natCast_re,← Finset.mul_sum,he,bell_all]
  ring

omit [Nonempty D] in
theorem acceptance_nonneg (hc : Channel C) : 0 ≤ accepts C := by
  obtain ⟨K,_,rfl⟩ := unitAmp_choi_decomposition hc
  rw [bell_all]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

theorem bell_promise (hc : Channel C) {ε : ℝ} (hε : 0 < ε)
    (hp : ε ≤ echoHalfDiamond C (choiOp 1)) :
    ε^2 / Fintype.card D ≤ 1-accepts C := by
  rw [div_le_iff₀' (by positivity)]
  exact (pow_le_pow_left₀ hε.le hp 2).trans (arbitrary_noise hc)

omit [Nonempty D] in
theorem exact_promise {U : Mat D} (hu : Uᴴ * U = 1) (hd : Fintype.card D = 2) :
    accepts (choiOp U) = 1 - echoHalfDiamond (choiOp U) (choiOp 1)^2 := by
  rw [accepts,rp_comm,receive_bell]
  exact qubit_exact hd hu

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.arbitrary_noise
#print axioms Phase.Certification.Finite.acceptance_nonneg
#print axioms Phase.Certification.Finite.bell_promise
#print axioms Phase.Certification.Finite.exact_promise

