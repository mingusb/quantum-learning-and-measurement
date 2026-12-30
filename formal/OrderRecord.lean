import OrderInterference

/-!
# A single apparatus valid for all the diagonal Kraus descriptions
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


open QuantumLearning.CombFactor Metrology

theorem apparatus {Ω : Type} [Fintype Ω] (H : Ω → Mat (Ix × Ix))
    (p : ∀ i, (H i).PosSemidef)
    (n : ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
      ((∑ i, H i)*ordinary (state3 x y z)).trace = 1) :
    ∃ (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (M : Ω → Mat ControlLab),
      Prepared (Sum.elim v w) ∧ Isometric U ∧ Isometric V ∧ Observable M ∧
      ∀ {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
        {A : l → PathAmp} {B : m → PathAmp} {C : n → PathAmp} {x y z : ℂ},
        Represents A x → Represents B y → Represents C z → ∀ i,
          (M i * physical v w U V A B C).trace =
          (H i * ordinary (state3 x y z)).trace := by
  obtain ⟨D,M,⟨v,w,U,V,hv,hu,hw,rfl⟩,hM,e⟩ := heterogeneous H p n
  refine ⟨v,w,U,V,M,hv,hu,hw,hM,?_⟩
  intro l m n _ _ _ A B C x y z hx hy hz i
  rw [interference v w U V hx hy hz, e]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.apparatus

