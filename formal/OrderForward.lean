import OrderFullDomain

/-!
# Tracing out the last output in the uncompressed circuit
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


open QuantumLearning.CombFactor

def front (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) (i : DoublePin) (b : Bit)
    (p : PairIx) : ℂ := U (b,p) i.1 * v i.2

def whole (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) : Matrix Lab Triple ℂ :=
  Matrix.of fun r i => if r.1 = low i.1 then
    front v U (pairBits i.1,pairBits i.2) (low i.2) r.2 else 0

theorem whole_append (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ)
    (r : Lab) (i : DoublePin) (a b : Bit) :
    whole v U r (appendPorts i a b) =
      if r.1 = a then front v U i b r.2 else 0 := by
  simp only [whole,Matrix.of_apply,appendPorts,(unpack _ _).1,(unpack _ _).2]

theorem whole_diagonal (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) :
    whole v U * copyBasis Ix = lastRows v U := by
  ext r i
  rw [Matrix.mul_apply]
  obtain ⟨a,t⟩ := r
  by_cases h : a = low i <;> simp [h,copyBasis, mul_ite,whole,lastRows,routed,splitRows,
    front,mul_diagonal]

def beforeTrace (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ)
    (i j : DoublePin) (b d : Bit) :=
  ∑ p, conj (front v U i b p) * front v U j d p

theorem whole_gram (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) (i j : DoublePin)
    (a b c d : Bit) :
    ((whole v U)ᴴ * whole v U) (appendPorts i a b) (appendPorts j c d) =
      if a = c then beforeTrace v U i j b d else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [conjTranspose_apply, whole_append, Complex.star_def]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = c
    · simp [h,beforeTrace]
    · simp [h]
  · intro k _ hk
    simp [hk]
  · simp

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.whole_append
#print axioms Phase.ThreeCalls.whole_diagonal
#print axioms Phase.ThreeCalls.whole_gram

