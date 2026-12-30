import OrderPairState

/-!
# The routed matrix is the output of the actual two-stage channel
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {k n : Type} [Fintype n]
theorem sandwich_sum (B : Matrix k n ℂ) (G : Mat n) (i j : k) :
    (B*G*Bᴴ) i j = ∑ a, ∑ b, B i a * G a b * conj (B j b) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Finset.sum_mul]
  rw [Finset.sum_comm]

def actLast (z : ℂ) (X : Mat Lab) : Mat Lab :=
  Matrix.of fun i j => X i j * qubit z i.1 j.1

theorem two_stage (U : Matrix Lab PairIx ℂ) (x y z : ℂ) :
    routed (splitRows U) * state3 x y z * (routed (splitRows U))ᴴ =
    actLast z (U * pairState x y * Uᴴ) := by
  ext i j
  obtain ⟨i,p⟩ := i
  obtain ⟨j,q⟩ := j
  rw [actLast,Matrix.of_apply,sandwich_sum,sandwich_sum, double_sum]
  simp only [routed,splitRows,Matrix.of_apply,(unpack _ _).1,(unpack _ _).2,pair_entry,
    ite_mul,zero_mul,apply_ite (⇑(starRingEnd ℂ)),map_zero,mul_ite,mul_zero,Finset.sum_ite_irrel,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const_zero,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem last_execute (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) (x y z : ℂ) :
    lastRows v U * state3 x y z * (lastRows v U)ᴴ =
    actLast z (U * (diagonal v * pairState x y * (diagonal v)ᴴ) * Uᴴ) := by
  rw [lastRows,two_stage,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.sandwich_sum
#print axioms Phase.ThreeCalls.two_stage
#print axioms Phase.ThreeCalls.last_execute

