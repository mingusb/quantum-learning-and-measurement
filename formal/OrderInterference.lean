import OrderPaths

/-!
# The physical output density retains every off-diagonal term between orders
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
    {A : l → PathAmp} {B : m → PathAmp} {C : n → PathAmp} {x y z : ℂ}

theorem record_state {a k : Type} [Fintype a] {b : Type} [Fintype b]
    (D : Matrix k a ℂ) (g : b → a → ℂ) (S : Mat a)
    (e : ∀ i j, (∑ t, g t i * conj (g t j)) = S i j) (r s : k) :
    (∑ t, (D *ᵥ g t) r * conj ((D *ᵥ g t) s)) = (D * S * Dᴴ) r s := by
  rw [sandwich_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← e, mulVec, dotProduct,map_sum, map_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  ring

def physical (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ)
    (A : l → PathAmp) (B : m → PathAmp) (C : n → PathAmp) : Mat ControlLab :=
  let out := fun k : l × m × n => both_orders v w U V (A k.1) (B k.2.1) (C k.2.2)
  Matrix.of fun r s => ∑ k, out k r * conj (out k s)

theorem interference (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ)
    (h : Represents A x) (p : Represents B y) (q : Represents C z) :
    physical v w U V A B C =
      twoRows v w U V * state3 x y z * (twoRows v w U V)ᴴ := by
  ext r s
  rw [← record_state _ _ _ (gate_mixture h p q)]
  simp only [physical,Matrix.of_apply,channels,controlled_paths]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.record_state
#print axioms Phase.ThreeCalls.interference

