import UnitaryEmits
import VectorOptimal

/-!
# Terminal isometry and the observed columns of a real controller
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

/-- An isometric readout of the surviving histories. -/
def Meter (K : MatrixPath r p) (m : ℕ) (E : Type) [Fintype E] [DecidableEq E]
    [Fintype F] (Y : H → (Fin p → ℝ) → F → ℂ) : Prop :=
  ∃ (X : H → (Fin p → ℝ) → E → ℂ) (R : Matrix F E ℝ),
    Play K E m X ∧ Rᵀ * R = 1 ∧ ∀ w, realAction R (X w) = Y w

theorem Emits.read [Fintype F] {x : H → E → ℝ} {b : H → Fin r → E → ℝ}
    (he : Emits K D m x b) (R : Matrix F E ℝ) (hR : Rᵀ * R = 1) :
    ∃ (Y : H → (Fin p → ℝ) → F → ℂ), Meter K m E Y ∧
      ∀ w, RealResponse D (Y w) (R *ᵥ x w) (fun i => R *ᵥ b w i) := by
  obtain ⟨X,hX,hr⟩ := he
  exact ⟨_,⟨X,R,hX,hR,fun _ => rfl⟩,fun w => (hr w).fixed R⟩

theorem Meter.mass [Fintype F] {Y : H → (Fin p → ℝ) → F → ℂ}
    (hy : Meter K m E Y) (hk : Adapted K D) (θ : Fin p → ℝ) :
    ∑ w : H × F, ‖Y w.1 θ w.2‖ ^ 2 ≤ 1 := by
  classical
  obtain ⟨X,R,hX,hR,hr⟩ := hy
  rw [Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum fun w _ => le_of_eq ?_) (hX.mass hk θ)
  change ∑ y, ‖Y w θ y‖ ^ 2 = _
  rw [← hr w]
  have hi : rawMass (realAction R (X w) θ) = rawMass (X w θ) :=
    congrArg (fun a : ℝ => a^2) ((liftIso R hR).norm_map (WithLp.toLp 2 (X w θ)))
  rw [← hi,rawMass,EuclideanSpace.norm_sq_eq]

/-- A real nominal column and r mutually orthogonal signal columns. -/
structure Columns (q : ℝ) (a : H → ℝ) (b : H → Fin r → ℝ) : Prop where
  nz : ∀ w, a w ≠ 0
  mass : ∑ w, a w ^ 2 = 1
  center : ∀ i, ∑ w, a w * b w i = 0
  gram : ∀ i t, ∑ w, b w i * b w t = if i = t then q else 0

def Reads (K : MatrixPath r p) (D : Matrix (Fin r) (Fin p) ℝ)
    (m : ℕ) (E : Type) [Fintype E] [DecidableEq E] (q : ℝ) : Prop :=
  ∃ (H F : Type) (_h : Fintype H) (_f : Fintype F)
    (Y : H → (Fin p → ℝ) → F → ℂ)
    (a : H × F → ℝ) (b : H × F → Fin r → ℝ),
    Meter K m E Y ∧ Columns q a b ∧
      ∀ w, RealResponse D (Y w) (fun j => a (w,j)) (fun t j => b (w,j) t)

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.Meter.mass

