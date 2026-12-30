import ResetBridgePriorOperational
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}

theorem scale_trace {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (X : Mat D) :
    traceNorm X = Fintype.card D * traceNorm (normalized X) := by
  have he : normalized X = ((Fintype.card D : ℝ)⁻¹) • X := by
    rw [normalized,invCard,← Complex.coe_smul]
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [he,traceNorm_smul _ (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

def tester (pre : Earlier T) (B A : Type)
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype A] [DecidableEq A] [Nonempty A] :
    Criterion (B × T × A) where
  gap X Y := pre.dist X Y / 2
  symm X Y := by rw [pre.dist_symm]
  triangle X Y Z := by linarith only [pre.dist_triangle X Y Z]
  cont X := (pre.dist_continuous X).div_const 2
  choi X Y hh := by
    rw [scale_trace]
    refine (mul_le_mul_of_nonneg_left (strategy_lower pre hh)
      (Nat.cast_nonneg (Fintype.card (B × T × A)))).trans_eq ?_
    rw [Earlier.dist]
    ring

theorem tester_le (pre : Earlier T) (X Y : Mat (B × T × A)) :
    (tester pre B A).gap X Y ≤ ‖X-Y‖/2 :=
  div_le_div_of_nonneg_right (pre.dist_le_op X Y) (by norm_num)

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.scale_trace
#print axioms QuantumLearning.Reset.CosinePrior.tester
#print axioms QuantumLearning.Reset.CosinePrior.tester_le
