import EchoObstructTensor
import CertUnitary

/-!
# From trace-preserving Choi matrices to complete Kraus families

The slot index convention is output first. The unstabilized channel
action on an arbitrary matrix factors over independent copies.
-/

open Matrix QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {D κ : Type} [Fintype D] [Fintype κ] {n : ℕ}

def unitAmpApply (C : Mat (D × D)) (X : Mat D) : Mat D :=
  Matrix.of fun i j => ∑ p, ∑ q, C (i,p) (j,q) * X p q

theorem unitAmpApply_choi (U X : Mat D) :
    unitAmpApply (choiOp U) X = U * X * Uᴴ := by
  ext i j : 1
  simp only [unitAmpApply, choiOp, choiKet, vecMulVec, Matrix.of_apply, Pi.star_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  ring

theorem unitAmpApply_kraus (K : κ → Mat D) (X : Mat D) :
    unitAmpApply (∑ j, choiOp (K j)) X = ∑ j, K j * X * (K j)ᴴ := by
  simp_rw [← unitAmpApply_choi]
  ext i j : 1
  simp only [unitAmpApply, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

theorem unitAmpApply_tensor (C : Mat (D × D)) (X : Fin n → Mat D) :
    unitAmpApply (echoChannelCopies n C) (tensor X) =
      tensor (fun b => unitAmpApply C (X b)) := by
  ext i j : 1
  simp only [unitAmpApply, echoChannelCopies, tensor, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => D)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.prod_sum (κ := fun _ : Fin n => D)]

theorem unitAmpApply_reference (C : Mat (D × D)) (X R : Mat D) :
    echoAmplified C (X ⊗ₖ R) = unitAmpApply C X ⊗ₖ R := by
  ext i j : 1
  simp [echoAmplified, unitAmpApply, Finset.sum_mul, mul_assoc]

variable [DecidableEq D]

theorem unitAmp_choi_decomposition {C : Mat (D × D)} (hc : Channel C) :
    ∃ K : D × D → Mat D, (∑ j, (K j)ᴴ * K j = 1) ∧ C = ∑ j, choiOp (K j) := by
  obtain ⟨Q,hq⟩ := positive_factor hc.1
  let K := fun j => Matrix.of (fun p q => star (Q j (p,q)))
  have he : C = ∑ j, choiOp (K j) := by
    ext i j : 1
    simp [hq, Matrix.mul_apply, Matrix.sum_apply, choiOp, choiKet, vecMulVec, K]
  refine ⟨K,?_,he⟩
  have ht : traceOut C = (∑ j, (K j)ᴴ * K j)ᵀ := by
    rw [he]
    ext i j : 1
    simp only [traceOut, Matrix.of_apply, Matrix.sum_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, choiOp, choiKet, vecMulVec, Pi.star_apply]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [hc.2] at ht
  simpa using congrArg Matrix.transpose ht.symm

#print axioms unitAmpApply_choi
#print axioms unitAmpApply_kraus
#print axioms unitAmpApply_tensor
#print axioms unitAmpApply_reference
#print axioms unitAmp_choi_decomposition
end Phase.UnitaryMemory

