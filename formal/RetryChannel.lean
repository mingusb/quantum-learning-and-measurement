import RetryComparison
import PaperAuditPooledSeparation

/-! # The same Choi matrices for the two experiments

Take the square root of each qutrit replacement channel, unvectorize
its columns, and leave the reference qutrit untouched.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker

open scoped MatrixOrder ComplexOrder
open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.Reset.Ports QuantumLearning.PaperAudit.Rotations QuantumLearning.PaperAudit.Quota

def kraus (X : Op) (j : Port) : Matrix D D ℂ :=
  Matrix.of fun i k => CFC.sqrt X (i,k) j

theorem represents {X : Op} (h : Channel X) :
    (∑ j, choiOp (kraus X j)) = X := by
  have hX : CFC.sqrt X * (CFC.sqrt X)ᴴ = X := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ h.1.nonneg
  refine Eq.trans ?_ hX
  ext ⟨i,k⟩ ⟨l,r⟩
  simp only [Matrix.sum_apply,choiOp,vecMulVec_apply,choiKet,kraus,of_apply,
    Pi.star_apply,Matrix.mul_apply,conjTranspose_apply]

lemma kraus_sum {X : Op} (h : Channel X) :
    (∑ j, (kraus X j)ᴴ * kraus X j) = 1 := by
  have ht := h.2
  rw [← represents h] at ht
  ext i k
  have he := congrArg (fun Z : Matrix D D ℂ => Z k i) ht
  simp only [traceOut,of_apply,Matrix.sum_apply,choiOp,vecMulVec_apply,Pi.star_apply,
    choiKet,Matrix.one_apply] at he
  rw [Finset.sum_comm] at he
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply]
  simpa only [mul_comm,eq_comm] using he

def onFirst (X : Op) (j : Port) : Op := kraus X j ⊗ₖ (1 : Matrix D D ℂ)

theorem onFirst_valid {X : Op} (h : Channel X) : valid (onFirst X) := by
  have eq (j : Port) : (onFirst X j)ᴴ * onFirst X j =
      ((kraus X j)ᴴ * kraus X j) ⊗ₖ (1 : Matrix D D ℂ) := by
    rw [onFirst,conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,Matrix.mul_one]
  unfold valid
  simp_rw [eq]
  calc
    _ = (∑ j, (kraus X j)ᴴ * kraus X j) ⊗ₖ (1 : Matrix D D ℂ) := by
      ext ⟨i,k⟩ ⟨l,r⟩
      simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
    _ = _ := by rw [kraus_sum h,one_kronecker_one]

structure FailedCalls where
  ch : Fin 3 → Label → Op
  channel : ∀ t g, Channel (ch t g)

def model (F : FailedCalls) (n : ℕ) : Substitution n Port where
  op := fun _ t g => onFirst (F.ch t g)
  ok := fun _ t g => onFirst_valid (F.channel t g)

lemma rate_noise (A : Label → Op) (g : Label) :
    atRate A (fun _ => noise) g = (1-noise) • choiOp (gate g) + noise • A g := by
  rw [atRate,QuantumLearning.GateTetra.mixed]
  congr 2
  ring

def pair (F : FailedCalls) (g : Label) : Matrix Space Space ℂ :=
  atRate (F.ch 0) (fun _ => noise) g ⊗ₖ atRate (F.ch 1) (fun _ => noise) g

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.represents
#print axioms QuantumLearning.GateTetra.Retry.kraus_sum
#print axioms QuantumLearning.GateTetra.Retry.onFirst_valid
#print axioms QuantumLearning.GateTetra.Retry.rate_noise
