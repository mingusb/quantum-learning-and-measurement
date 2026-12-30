import ResetBridgeDiamondBlock
import BlockChannel

/-!
# Linking two positive block matrices through a quantum channel
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

namespace Diamond

open QuantumLearning.Block.Lower

universe u v w

open QuantumLearning.Block.Last (channel channel_tp Device)
open scoped Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
  {R : Type u} {e : Type v} [Fintype e] {f : Type w} [Fintype f]
  {P X Q : Mat (B × A)} {U Z W : Mat (A × R)}


def act (C : Matrix (B × A) e ℂ) (D : Matrix (A × R) f ℂ) :
    Matrix (B × R) (e × f) ℂ :=
  Matrix.of fun i j => ∑ p, C (i.1,p) j.1 * D (p,i.2) j.2

theorem channel_gram (C E : Matrix (B × A) e ℂ) (D G : Matrix (A × R) f ℂ) :
    channel (C*Eᴴ) (D*Gᴴ) =
      (Fintype.card B : ℂ)⁻¹ • (act C D * (act E G)ᴴ) := by
  ext i j
  simp only [channel,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    conjTranspose_apply,Fintype.sum_prod_type,act,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext p; rw [Finset.sum_comm]
    arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext y; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  ring

variable [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R]

theorem linked (hx : (fromBlocks P X Xᴴ Q).PosSemidef)
    (hz : (fromBlocks U Z Zᴴ W).PosSemidef) :
    (fromBlocks (channel P U) (channel X Z) (channel X Z)ᴴ (channel Q W)).PosSemidef := by
  obtain ⟨C,E,rfl,rfl,rfl⟩ := split_rows hx
  obtain ⟨D,G,rfl,rfl,rfl⟩ := split_rows hz
  have hc : 0 ≤ (Fintype.card B : ℂ)⁻¹ := by positivity
  have h := (rows_psd (act C D) (act E G)).smul hc
  rw [fromBlocks_smul] at h
  rw [channel_gram,channel_gram,channel_gram,conjTranspose_smul,
    conjTranspose_mul,conjTranspose_conjTranspose,star_inv₀,star_natCast]
  exact h

omit [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] in
lemma scale (a : ℝ) (P : Mat (B × A)) (Z : Mat (A × R)) :
    channel (a • P) Z = a • channel P Z := by
  ext i j
  simp only [channel,Matrix.of_apply,Matrix.smul_apply,← Complex.coe_smul,smul_eq_mul,
    mul_assoc,← Finset.mul_sum]
  ring

end Diamond
end QuantumLearning.Reset.Testing

#print axioms QuantumLearning.Reset.Testing.Diamond.linked
#print axioms QuantumLearning.Reset.Testing.Diamond.channel_gram
