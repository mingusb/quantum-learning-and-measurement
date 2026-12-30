import WordSpectralPole

/-!
# A Hermitian matrix with the same eigenspaces
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}

lemma hermitian_fraction (ha : IsUnit A) (he : Aᴴ * B = Bᴴ * A) :
    (B * A⁻¹).IsHermitian := by
  have h := A.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp ha)
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_one] at h'
  rw [Matrix.IsHermitian,conjTranspose_mul]
  calc
    _ = (A⁻¹)ᴴ * Bᴴ * (A * A⁻¹) := by rw [h, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc (A⁻¹)ᴴ Bᴴ,← he,
      ← Matrix.mul_assoc,h', Matrix.one_mul]

theorem cayley (hu : Uᴴ*U=1) :
    ∃ (z : ℂ) (H : Mat n), H.IsHermitian ∧
      H*(z • (1:Mat n) - U) = Complex.I • (z • (1:Mat n) + U) := by
  obtain ⟨z,hn,hz⟩ := pole U
  let A := z • (1:Mat n) - U
  let B := Complex.I • (z • (1:Mat n) + U)
  refine ⟨z,B*A⁻¹,hermitian_fraction hz ?_,?_⟩
  · simp only [A,B,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
      conjTranspose_add,Complex.star_def,Complex.conj_I,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.one_mul,
      Matrix.mul_one,hu]
    have hg : z • (conj z) • (1:Mat n) = 1 := by rw [smul_smul, Complex.mul_conj',hn]; simp
    rw [smul_sub z, smul_comm z (-Complex.I), smul_add z, hg]
    module
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp hz),
      Matrix.mul_one]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.hermitian_fraction
#print axioms QuantumLearning.WordSpectral.cayley

