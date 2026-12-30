import CertFiniteImprovement

/-!
# Independent Bell tests, all accuracies, and the zero error endpoint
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

theorem repeat_bound {f a : ℝ} (hf : 0 ≤ f) (ha : a ≤ 1-f) (n : ℕ) :
    f^n ≤ Real.exp (-(n*a)) := by
  rw [← mul_neg,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hf ((le_sub_comm.mp ha).trans (Real.one_sub_le_exp_neg a)) _

theorem all_trials [Nonempty D] {C : Mat (D × D)} (hc : Channel C)
    {ε : ℝ} (hε : 0 < ε) (hp : ε ≤ echoHalfDiamond C (choiOp 1)) (n : ℕ) :
    accepts C ^ n ≤ Real.exp (-(n*(ε^2 / Fintype.card D))) :=
  repeat_bound (acceptance_nonneg hc) (bell_promise hc hε hp) n

theorem exact_trials (hd : Fintype.card D = 2) (ha : Aᴴ*A=1) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ε ≤ echoHalfDiamond (choiOp A) (choiOp 1)) (n : ℕ) :
    accepts (choiOp A)^n ≤ (1-ε^2)^n := by
  apply pow_le_pow_left₀ (acceptance_nonneg (unitary_channel _ ha))
  rw [exact_promise ha hd]
  exact sub_le_sub_left (pow_le_pow_left₀ hε hp 2) _

theorem zero_error (hd : Fintype.card D = 2) (ha : Aᴴ*A=1)
    (hp : 1 ≤ echoHalfDiamond (choiOp A) (choiOp 1)) :
    accepts (choiOp A) = 0 := by
  have he := exact_trials hd ha zero_le_one hp 1
  rw [pow_one,one_pow,sub_self,pow_one] at he
  exact le_antisymm he (acceptance_nonneg (unitary_channel _ ha))

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.repeat_bound
#print axioms Phase.Certification.Finite.all_trials
#print axioms Phase.Certification.Finite.exact_trials
#print axioms Phase.Certification.Finite.zero_error

