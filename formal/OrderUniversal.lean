import OrderShortFull

/-!
# Full two-order theorem for the independently normalized product experiment
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


open QuantumLearning.CombFactor
variable {Ω : Type} [Fintype Ω]

theorem universal_two {H : Ω → Mat Triple} (t : FullTest H) :
    ∃ (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (M : Ω → Mat ControlLab),
      Prepared (Sum.elim v w) ∧ Isometric U ∧ Isometric V ∧ Observable M ∧
      FullTest (fun i => (both_full v w U V)ᴴ * M i * both_full v w U V) ∧
      ∀ {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
        {A : l → PathAmp} {B : m → PathAmp} {C : n → PathAmp} {x y z : ℂ},
        Represents A x → Represents B y → Represents C z → ∀ i,
          (M i * physical v w U V A B C).trace =
          (H i * tensor3 (ordinary (qubit x)) (ordinary (qubit y)) (ordinary (qubit z))).trace := by
  obtain ⟨v,w,U,V,M,hv,hu,hw,hM,e⟩ := apparatus H t.1 (restriction t.2)
  refine ⟨v,w,U,V,M,hv,hu,hw,hM,⟨fun i => (hM.1 i).conjTranspose_mul_mul_same _,?_⟩,?_⟩
  · rw [← Matrix.sum_mul,← Matrix.mul_sum,hM.2,Matrix.mul_one]
    exact both_normal hv hu hw
  · intro l m n _ _ _ A B C x y z hx hy hz i
    rw [product_choi,e hx hy hz]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.universal_two

