import ResetBridgeMass

/-!
# Actual derivatives through one archive instruction and tensor product
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open scoped Kronecker
namespace Archive

variable {n α β γ ι : Type} [Fintype n] [DecidableEq n]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ}

def action (A : Matrix β α ℂ) : Mat α →ₗ[ℝ] Mat β where
  toFun Z := A * Z * Aᴴ
  map_add' := by intro U W; rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intro t U; rw [Matrix.mul_smul,Matrix.smul_mul];rfl

variable {t : ℝ} {Z : Mat α} {ρ : ℝ → Mat α} {f : ℝ → Mat n}

lemma action_derivative (h : HasDerivAt ρ Z t) (A : Matrix β α ℂ) :
    HasDerivAt (fun u => A * ρ u * Aᴴ) (A * Z * Aᴴ) t :=
  (action A).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma tensor_derivative {σ : ℝ → Mat β} {T : Mat β}
    (h : HasDerivAt ρ Z t) (g : HasDerivAt σ T t) :
    HasDerivAt (fun u => ρ u ⊗ₖ σ u) (Z ⊗ₖ σ t + ρ t ⊗ₖ T) t := by
  have h' : HasDerivAt (fun u => fun i j => (ρ u ⊗ₖ σ u) i j)
      (fun i j => (Z ⊗ₖ σ t + ρ t ⊗ₖ T) i j) t := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    exact (derivative_entry h i.1 j.1).mul (derivative_entry g i.2 j.2)
  exact h'

variable {B : Matrix γ (Fin M → n) ℂ}

lemma branch_derivative (A : Matrix β α ℂ) (B : Matrix γ (Fin M → n) ℂ)
    (h : HasDerivAt ρ Z t) (g : HasDerivAt f E t) :
    HasDerivAt (fun u => branch A B (f u) (ρ u))
      ((A * Z * Aᴴ) ⊗ₖ output B (f t) + (A * ρ t * Aᴴ) ⊗ₖ change B (f t) E) t :=
  tensor_derivative (action_derivative h A) (action_derivative (copies_derivative g M) B)

variable {κ : Type} [Fintype κ] {U W : Matrix α κ ℂ}

def remainder (A : Matrix β α ℂ) (B : Matrix γ (Fin M → n) ℂ)
    (X E R : Mat n) (U : Matrix α κ ℂ) : Mat (β × γ) :=
  ((A*U)*(A*U)ᴴ) ⊗ₖ (change B X R + (change B X E).trace.re • output B X)

theorem product_derivative (A : Matrix β α ℂ)
    (hρ : ρ t = U*Uᴴ) (h : HasDerivAt ρ (velocityOf U W + Z) t)
    (g : HasDerivAt f (E+R) t)
    {D T : Matrix γ (Fin M → n) ℂ}
    (hD : output B (f t) = D*Dᴴ)
    (hT : change B (f t) E = velocityOf D T + (change B (f t) E).trace.re • output B (f t)) :
    let u := (A*U) ⊗ₖ D
    let w := productVelocity (A*U) (A*W) D T
    branch A B (f t) (ρ t) = u * uᴴ ∧
      HasDerivAt (fun x => branch A B (f x) (ρ x))
        (velocityOf u w + (branch A B (f t) Z + remainder A B (f t) E R U)) t := by
  dsimp only
  constructor
  · rw [branch,hρ,transport_rect,hD,conjTranspose_kronecker,← mul_kronecker_mul]
  · have hb := branch_derivative A B h g
    rw [hρ,transport_rect,Matrix.mul_add,Matrix.add_mul,change_add,hT] at hb
    have he : A * velocityOf U W * Aᴴ = velocityOf (A*U) (A*W) := by
      rw [velocityOf,Matrix.mul_add,Matrix.add_mul,transport_rect,transport_rect,velocityOf]
    rw [he,add_kronecker,kronecker_add,kronecker_add] at hb
    rw [product_law,← hD,branch,remainder,kronecker_add]
    convert hb using 1
    abel

end Archive
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Archive.product_derivative
