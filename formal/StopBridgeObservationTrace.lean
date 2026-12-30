import StopBridgeSensitivity
import StopBridgeSector
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

def cross (n : ℕ) (U V : Mat D) : Mat (Slots n D) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (IsLinearMap.mk'
    (fun G : Mat (Slots n D) => star (productKet n U) ⬝ᵥ G *ᵥ productKet n V) (by
      constructor <;> intros <;> simp only [Matrix.add_mulVec,dotProduct_add,
        Matrix.smul_mulVec,dotProduct_smul]))

def probability (n : ℕ) (U : Mat D) : Mat (Slots n D) →L[ℝ] ℝ :=
  Complex.reCLM.comp (cross n U U)

omit [DecidableEq D] in
theorem probability_eq (M : Mat (Slots n D)) (U : Mat D) :
    probability n U M = rp M (copies n (choiOp U)) := by
  rw [rp,product_outer,trace_outer]
  rfl

omit [DecidableEq D] in
theorem cross_eq (R : Mat (Slots n D)) (U V : Mat D) :
    cross n U V (Rᴴ * R) = star (R *ᵥ productKet n U) ⬝ᵥ (R *ᵥ productKet n V) := by
  change star _ ⬝ᵥ (Rᴴ * R) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec]

omit [DecidableEq D] in
theorem positive (hp : M.PosSemidef) (U : Mat D) : 0 ≤ probability n U M := by
  rw [probability_eq,product_outer]
  exact rp_nonneg hp (Matrix.posSemidef_vecMulVec_self_star _)

omit [DecidableEq D] in
theorem square (R : Mat (Slots n D)) (U : Mat D) :
    probability n U (Rᴴ * R) = ∑ i, ‖(R *ᵥ productKet n U) i‖^2 := by
  change (cross n U U (Rᴴ * R)).re = _
  rw [cross_eq]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]

theorem root (hp : M.PosSemidef) (U V : Mat D) :
    ‖cross n U V M‖ ≤ √(probability n U M) * √(probability n V M) := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  change M = Rᴴ * R at hR
  rw [hR,cross_eq,square,square,dotProduct]
  refine (norm_sum_le _ _).trans ?_
  simp only [Pi.star_apply,Complex.star_def,norm_mul,Complex.norm_conj]
  simpa only [squareLaw,sqrt_sq (norm_nonneg _)] using
    block_bound (R *ᵥ productKet n U) (R *ᵥ productKet n V)

#print axioms positive
#print axioms root
end Observations
end Phase.Certification.Integrated
