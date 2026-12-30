import CertAmplitude

/-!
# A channel-preserving change of Kraus representation

The new family has exactly the same unscaled Choi matrix and input
normalization. Its first Kraus matrix is the overlap-weighted sum.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.Certification
open Phase.UnitaryMemory

variable {D κ : Type} [Fintype D] [DecidableEq D] [Fintype κ]

theorem cert_refactor (K : κ → Mat D) (hk : ∑ j, (K j)ᴴ * K j = 1)
    {U : Mat D} (hu : Uᴴ * U = 1) {r : Ket D} (hr : ‖r‖ = 1) :
    ∃ H : Option (Option κ) → Mat D, H none = certAmplitude K U r ∧
      (∑ i, (H i)ᴴ * H i = 1) ∧ (∑ i, choiOp (H i) = ∑ j, choiOp (K j)) := by
  let H := certAugment K (certOverlap K U r) (certAmplitude K U r)
  have hp := cert_augment_pair K (cert_overlap_bound K hk hu hr) (certAmplitude K U r) rfl
  refine ⟨H,rfl,?_,?_⟩
  · rw [← hk]
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun b z => star (K b z i) * K b z j)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simpa only [mul_comm] using hp z j z i
  · ext ⟨i,j⟩ ⟨k,l⟩
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact hp i j k l

theorem cert_contraction (K : κ → Mat D) (hk : ∑ j, (K j)ᴴ * K j = 1)
    {U : Mat D} (hu : Uᴴ * U = 1) {r : Ket D} (hr : ‖r‖ = 1) :
    ‖certAmplitude K U r‖ ≤ 1 := by
  obtain ⟨H,he,hh,_⟩ := cert_refactor K hk hu hr
  rw [← he]
  apply channel_norm_le
  apply echo_contract
  rw [← channelRest_gram hh]
  exact Matrix.posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

theorem cert_choi_apply (U : Mat D) (X : Mat (D × D)) :
    echoAmplified (choiOp U) X = channelTarget U X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [channelTarget, channelTail, echoAmplified, choiOp, choiKet, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul, vecMulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem cert_choi_amplify (K : κ → Mat D) (X : Mat (D × D)) :
    echoAmplified (∑ j, choiOp (K j)) X = channelAmplify K X := by
  have he : echoAmplified (∑ j, choiOp (K j)) X = ∑ j, echoAmplified (choiOp (K j)) X := by
    ext i j
    simp only [echoAmplified, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he]
  simp_rw [cert_choi_apply]
  rfl

#print axioms cert_refactor
#print axioms cert_contraction
#print axioms cert_choi_amplify

end Phase.Certification

