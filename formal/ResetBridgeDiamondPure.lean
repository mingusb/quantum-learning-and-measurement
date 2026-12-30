import ResetBridgeDiamondChannel

/-!
# A pure input reproduces every one-slot tester compression
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

namespace Diamond

open QuantumLearning.Block.Lower

universe u v w

open QuantumLearning.Block.Last (channel channel_tp)
open scoped Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
  {R : Type u} {e : Type v} [Fintype e] {f : Type w} [Fintype f]
  {P X Q : Mat (B × A)} {U Z W : Mat (A × R)}

open QuantumLearning.CombFactor hiding traceNorm

open _root_.Phase.UnitaryMemory (choiKet choiOp fold_kets)
variable [DecidableEq B] [DecidableEq A]


def pull (B : Type) [Fintype B] [DecidableEq B] (L : Mat A) : Mat (B × A) :=
  Real.sqrt (Fintype.card B : ℝ)⁻¹ • carry B L

omit [DecidableEq A] in
lemma square_scale (L : Mat A) :
    (pull B L)ᴴ * pull B L = carry B ((Fintype.card B : ℂ)⁻¹ • (Lᴴ * L)) := by
  rw [pull,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← sq,Real.sq_sqrt (by positivity),carry_adjoint,carry_mul,
    carry_smul,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.coe_smul]

omit [DecidableEq A] in
lemma pull_sandwich (L : Mat A) (X : Mat (B × A)) :
    pull B L * X * (pull B L)ᴴ =
      (Fintype.card B : ℂ)⁻¹ • (carry B L * X * (carry B L)ᴴ) := by
  rw [pull,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← sq,Real.sq_sqrt (by positivity),
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.coe_smul]

omit [DecidableEq A] in
lemma pure_output (L : Mat A) (X : Mat (B × A)) :
    channel X (choiOp Lᵀ) = pull B L * X * (pull B L)ᴴ := by
  rw [pull_sandwich]
  ext i j
  simp [channel,choiOp,choiKet,vecMulVec,carry,Matrix.mul_apply,Fintype.sum_prod_type,
    conjTranspose_apply,kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite,Finset.sum_mul]
  left
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [DecidableEq A] in
lemma pure_trace (L : Mat A) : (choiOp Lᵀ).trace = (Lᴴ * L).trace := by
  simp only [choiOp,choiKet,trace,diag_apply,vecMulVec,Pi.star_apply,transpose_apply,
    Fintype.sum_prod_type,Matrix.mul_apply,conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Nonempty B]

theorem purification {F : Mat (B × A)} (hf : tester (space B A) F) :
    ∃ L : Mat A, (choiOp Lᵀ).trace = 1 ∧ (pull B L)ᴴ * pull B L = F := by
  let L := CFC.sqrt (traceOut F)
  have he : Lᴴ * L = traceOut F := by
    rw [show L = CFC.sqrt (traceOut F) from rfl,root,
      CFC.sqrt_mul_sqrt_self _ (foldPSD hf.1).nonneg]
  exact ⟨L,by rw [pure_trace,he,foldTrace,hf.trace],
    by rw [square_scale,he,← normalization hf]⟩

variable [Nonempty A]

theorem pure_attains (hx : X.IsHermitian) :
    ∃ x : A × A → ℂ, (vecMulVec x (star x)).trace = 1 ∧
      traceNorm (channel X (vecMulVec x (star x))) = support (space B A) X := by
  obtain ⟨F,hf,he⟩ := (tester_maximum (proper B A) hx).1
  obtain ⟨L,ht,hl⟩ := purification hf
  refine ⟨choiKet Lᵀ,ht,?_⟩
  change traceNorm (channel X (choiOp Lᵀ)) = _
  rw [pure_output,output_invariant _ hx,hl,he]

end Diamond
end QuantumLearning.Reset.Testing

#print axioms QuantumLearning.Reset.Testing.Diamond.purification
#print axioms QuantumLearning.Reset.Testing.Diamond.pure_attains
