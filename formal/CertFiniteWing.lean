import CertFiniteCoherence

/-!
# Cross operators stay off diagonal through the flags, calls and discard space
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

def wing (Z : Matrix D J ℂ) : Mat (J ⊕ D) := fromBlocks 0 0 Z 0

omit [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J] in
theorem wing_sum (f : κ → Matrix D J ℂ) :
    ∑ i, wing (f i) = wing (∑ i, f i) := by
  ext (a|a) (b|b) : 1 <;> simp [wing,Matrix.sum_apply]

omit [DecidableEq D] [DecidableEq J] in
theorem wing_map {P Q : Type} (M : Matrix P J ℂ) (N : Matrix Q D ℂ) (Z : Matrix D J ℂ) :
    fromBlocks M 0 0 N * wing Z * (fromBlocks M 0 0 N)ᴴ = wing (N * Z * Mᴴ) := by
  simp only [wing,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,zero_add,add_zero]

omit [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J] in
theorem wing_diag (Z : Matrix D J ℂ) (i : J ⊕ D) : wing Z i i = 0 := by
  cases i <;> rfl

omit [Fintype J] [DecidableEq D] in
theorem zero_on_reset (o : J) (M : Mat D) (i : D) (h : (M * X * Mᴴ) i i = 0) :
    channelResetRow o M i * X * (channelResetRow o M i)ᴴ = 0 := by
  ext a b : 1
  by_cases ha : a = o
  · by_cases hb : b = o
    · simp only [Matrix.mul_apply] at h
      simpa [channelResetRow,Matrix.mul_apply,ha,hb] using h
    · simp [Matrix.mul_apply,channelResetRow,hb]
  · simp [Matrix.mul_apply,channelResetRow,ha]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.wing_sum
#print axioms Phase.Certification.Finite.wing_map
#print axioms Phase.Certification.Finite.wing_diag
#print axioms Phase.Certification.Finite.zero_on_reset

