import PaperAuditProcessWeight

/-!
# Extension of the score slack from Hermitian tests
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

/-- The slack, as one real linear form on a block matrix. -/
def slack (A : L → Mat D) (c : ℝ) : Mat (D × L) →ₗ[ℝ] ℝ where
  toFun T := c * (∑ i, rp 1 (T.blockDiag i)) - score A T.blockDiag
  map_add' S T := by
    simp only [blockDiag_add, Pi.add_apply, rp_add, sum_add_distrib, score]
    ring
  map_smul' a T := by
    simp only [blockDiag_smul, Pi.smul_apply, rp_smul, score, ← mul_sum, RingHom.id_apply,
      smul_eq_mul]
    ring

lemma slack_nonneg {A : L → Mat D} {c : ℝ} (ha : ∀ i, (A i).PosSemidef)
    (hc : c ∈ upperBounds (values V A)) (T : Mat (D × L)) (ht : T ∈ slab L V)
    (hp : (T + Tᴴ).PosSemidef) : 0 ≤ slack A c T := by
  have hh (P : Mat D) (hp : P.IsHermitian) (i : L) :
      rp P ((T+Tᴴ).blockDiag i) = rp P (T.blockDiag i) + rp P (T.blockDiag i) := by
    rw [blockDiag_add, Pi.add_apply, blockDiag_conjTranspose, rp_add, rp_conj hp]
  have hs : ∀ i, ((T+Tᴴ).blockDiag i).PosSemidef := fun i =>
    hp.submatrix (fun d => (d,i))
  have hn : ∀ P, proc V P →
      (∑ i, rp P ((T+Tᴴ).blockDiag i)) = ∑ i, rp 1 ((T+Tᴴ).blockDiag i) := by
    intro P hP
    simp only [hh _ hP.1.isHermitian, hh _ isHermitian_one, sum_add_distrib, ht P hP]
  have h := homogeneous hc hs hn
  simp only [score, hh 1 isHermitian_one, hh _ (ha _).isHermitian, sum_add_distrib] at h
  change 0 ≤ c * (∑ i, rp 1 (T.blockDiag i)) - ∑ i, rp (A i) (T.blockDiag i)
  linarith

#print axioms slack_nonneg
end QuantumLearning.ProcessReading
