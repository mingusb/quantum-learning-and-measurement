import CertFinitePass

/-!
# The complete coherence column, including contributions of arbitrary inputs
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

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)
variable {V : Matrix D J ℂ} {K : κ → Mat D} {r : Ket D}

variable {ρ : Mat (Lab J)} {o : Aux D → Lab J}

def signal (ρ : Mat (Lab J)) : Col J := ρ.toBlocks₂₁

omit [DecidableEq D] [Fintype J] [DecidableEq J] in
theorem encoded (r : Ket D) (V : Matrix D J ℂ) (A : Mat D) :
    (encode r V)ᴴ * (flagged A * encode r V) =
      fromBlocks ((input r)ᴴ * (A * input r)) 0 0 (Vᴴ * (A * V)) := by
  simp only [encode,flagged,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]

omit [DecidableEq J] in
theorem block_column (A : Mat Unit) (B : Mat J) (ρ : Mat (Lab J)) (i : J) :
    (fromBlocks A 0 0 B * ρ * (fromBlocks A 0 0 B)ᴴ) (.inr i) (.inl ()) =
      conj (A () ()) * (B * signal ρ) i () := by
  conv_lhs => rw [← fromBlocks_toBlocks ρ]
  simp only [fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,zero_add,add_zero,fromBlocks_apply₂₁,signal]
  rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply,Complex.star_def,mul_comm]

theorem column_law (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) (o : Aux D → Lab J)
    (ρ : Mat (Lab J)) :
    signal (oneCall K r V o ρ) = (Vᴴ * certAmplitude K 1 r * V) * signal ρ := by
  ext i j : 1
  cases j
  change oneCall K r V o ρ (.inr i) (.inl ()) = _
  rw [oneCall_off,certAmplitude,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_mul,Matrix.sum_apply]
  simp only [encoded,block_column,input_element,certOverlap,
    show act 1 r = r by simp [act],Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_assoc]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.encoded
#print axioms Phase.Certification.Finite.block_column
#print axioms Phase.Certification.Finite.column_law

