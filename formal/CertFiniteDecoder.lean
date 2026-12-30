import CertFiniteCompression
import CertPower

/-!
# A deterministic decoder that erases the local flag and records no failure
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

def complement (V : Matrix D J ℂ) : Mat D := 1 - V*Vᴴ
def decoder (o : D → J) (V : Matrix D J ℂ) : Option D → Matrix J D ℂ
  | none => Vᴴ
  | some i => channelResetRow (o i) (complement V) i

theorem decode_complete (o : D → J) (hv : Vᴴ*V=1) :
    ∑ i, (decoder o V i)ᴴ * decoder o V i = 1 := by
  have hh : ∑ i, (channelResetRow (o i) (complement V) i)ᴴ * channelResetRow (o i)
      (complement V) i = (complement V)ᴴ * complement V := by
    ext a b
    simp [channelResetRow,Matrix.sum_apply,Matrix.mul_apply]
  rw [Fintype.sum_option]
  simp only [decoder,hh]
  simp only [conjTranspose_conjTranspose,complement,conjTranspose_sub,
    conjTranspose_one,conjTranspose_mul]
  have h : V * Vᴴ * (V*Vᴴ) = V*Vᴴ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h,sub_self,sub_zero,
    add_sub_cancel]

omit [DecidableEq D] [Fintype J] in
theorem reset_off {a b : J} (h : a ≠ b) (i : D) (o : D → J) (M : Mat D) :
    (channelResetRow (o i) M i * A * (channelResetRow (o i) M i)ᴴ) a b = 0 := by
  by_cases hm : a = o i
  · have he : b ≠ o i := fun e => h (hm.trans e.symm)
    simp [Matrix.mul_apply,channelResetRow,he]
  · simp [Matrix.mul_apply,channelResetRow,hm]

theorem decoder_off (o : D → J) {a b : J} (h : a ≠ b) (A : Mat D) (V : Matrix D J ℂ) :
    channelMap (decoder o V) A a b = (Vᴴ*A*V) a b := by
  simp only [channelMap,Matrix.sum_apply,Fintype.sum_option,decoder,reset_off h,
    Finset.sum_const_zero,add_zero,conjTranspose_conjTranspose]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.decode_complete
#print axioms Phase.Certification.Finite.reset_off
#print axioms Phase.Certification.Finite.decoder_off

