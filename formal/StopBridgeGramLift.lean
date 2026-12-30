import StopBridgeChordPower
import StopBridgeStinespring

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}
open Phase.Operations

omit [DecidableEq B] [DecidableEq A] in
theorem readout_isometry {M : Matrix R A ℂ} {H : Matrix B A ℂ}
    (hm : ∃ Q : Matrix A R ℂ, M * Q = 1) (he : Hᴴ * H = Mᴴ * M) :
    ∃ J : Matrix B R ℂ, Jᴴ * J = 1 ∧ J * M = H := by
  obtain ⟨Q,hq⟩ := hm
  let J := H * Q
  have hj : Jᴴ * J = 1 := by
    unfold J
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Qᴴ,he,
      ← Matrix.mul_assoc,← Matrix.conjTranspose_mul,hq,Matrix.conjTranspose_one,
      Matrix.one_mul,hq]
  have hu : Jᴴ * H = M := by
    unfold J
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,he,← Matrix.mul_assoc,
      ← Matrix.conjTranspose_mul,hq,Matrix.conjTranspose_one,Matrix.one_mul]
  refine ⟨J,hj,?_⟩
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  have hv : Hᴴ * J = Mᴴ := by
    rw [← hu,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_assoc _ Jᴴ,hj,Matrix.mul_one,
    Matrix.mul_assoc _ Jᴴ,hu,← Matrix.mul_assoc _ J,hv,he,sub_self]

def prepare (M : Matrix R (D × A) ℂ) : Matrix (D × R) A ℂ :=
  Matrix.of fun i j => M i.2 (i.1,j)

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] in
lemma environment_prepare (M : Matrix R (D × A) ℂ) : environment (prepare M) = M := rfl

lemma prepare_action (M : Matrix R (D × A) ℂ) (X : Mat D) :
    carry D M * channelEmbed X = (X ⊗ₖ (1 : Mat R)) * prepare M := by
  ext ⟨i,r⟩ v
  simp [channelEmbed,prepare,carry,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,mul_comm]

omit [DecidableEq B] in
theorem thin_probe {G : Mat (D × A)} {H : Matrix B (D × D × A) ℂ}
    (hg : G.PosSemidef) (he : Hᴴ * H = carry D G) :
    ∃ (L : Matrix (D × Fin G.rank) A ℂ) (J : Matrix B (D × Fin G.rank) ℂ),
      Minimal L ∧ Jᴴ * J = 1 ∧
      ∀ X : Mat D, J * ((X ⊗ₖ (1 : Mat (Fin G.rank))) * L) = H * channelEmbed X := by
  obtain ⟨M,hM⟩ := thin_gram hg
  have hm : ∃ Q : Matrix (D × A) (Fin G.rank) ℂ, M*Q = 1 := by
    rw [right_inverse_iff,← Matrix.rank_conjTranspose_mul_self M,hM,Fintype.card_fin]
  have hq : ∃ Q : Matrix (D × D × A) (D × Fin G.rank) ℂ, carry D M * Q = 1 := by
    obtain ⟨Q,hQ⟩ := hm
    refine ⟨carry D Q,?_⟩
    rw [carry,carry,← Matrix.mul_kronecker_mul,Matrix.one_mul,hQ,Matrix.one_kronecker_one]
  have hh : Hᴴ * H = (carry D M)ᴴ * carry D M := by
    rw [he,carry_adjoint,carry_mul,hM]
  obtain ⟨J,hj,hjM⟩ := readout_isometry hq hh
  refine ⟨prepare M,J,hm,hj,fun X => ?_⟩
  rw [← prepare_action,← Matrix.mul_assoc,hjM]

#print axioms readout_isometry
#print axioms thin_probe
end Phase.Radius
