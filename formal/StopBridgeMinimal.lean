import StopBridgeMarginal
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e] in
theorem environment_injective :
    Function.Injective (environment (a:=a) (b:=b) (e:=e)) := by
  intro Y Z he
  ext ⟨i,u⟩ x
  exact Matrix.ext_iff.mpr he u (i,x)

omit [Fintype a] [DecidableEq a] [DecidableEq e] [Fintype h] [DecidableEq h] in
theorem env_action (S : Matrix h e ℂ) (Y : Matrix (b × e) a ℂ) :
    environment (((1:Mat b) ⊗ₖ S) * Y) = S * environment Y := by
  ext i ⟨j,x⟩
  simp [environment,Matrix.mul_apply,Matrix.kroneckerMap_apply,Fintype.sum_prod_type,
    Matrix.one_apply]

omit [DecidableEq h] in
theorem minimal_alignment {Y : Matrix (b × e) a ℂ} {Z : Matrix (b × h) a ℂ}
    (hm : Minimal Y) (he : cross Z Z = cross Y Y) :
    ∃ S : Matrix h e ℂ, Sᴴ * S = 1 ∧ ((1:Mat b) ⊗ₖ S)*Y = Z := by
  obtain ⟨S,hs,ha⟩ := minimal_isometry hm he
  exact ⟨S,hs,environment_injective ((env_action _ _).trans ha)⟩

omit [DecidableEq e] [DecidableEq h] in
theorem project_left (S : Matrix h e ℂ) (Y : Matrix (b × e) a ℂ) (Z : Matrix (b × h) a ℂ) :
    cross Z (((1:Mat b) ⊗ₖ S) * Y) = cross (((1:Mat b) ⊗ₖ Sᴴ) * Z) Y := by
  apply on_units
  intro x y
  ext i j
  rw [← cross_to_gram,← cross_to_gram,env_action,env_action,conjTranspose_mul,
    Matrix.mul_assoc]

omit [DecidableEq e] [DecidableEq h] in
theorem project_right (S : Matrix h e ℂ) (Y : Matrix (b × e) a ℂ) (Z : Matrix (b × h) a ℂ) :
    cross (((1:Mat b) ⊗ₖ S) * Y) Z = cross Y (((1:Mat b) ⊗ₖ Sᴴ) * Z) := by
  apply on_units
  intro x y
  ext i j
  rw [← cross_to_gram,← cross_to_gram,env_action,env_action,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [DecidableEq h] [Fintype e] in
theorem env_isometry {S : Matrix h e ℂ} (hs : Sᴴ * S = 1) (b : Type)
    [Fintype b] [DecidableEq b] :
    ((1:Mat b) ⊗ₖ S)ᴴ * ((1:Mat b) ⊗ₖ S) = 1 := by
  rw [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    hs,one_kronecker_one]

omit [DecidableEq h] [Fintype a] [DecidableEq a] in
theorem project_nominal {S : Matrix h e ℂ} (hs : Sᴴ * S = 1)
    (Y : Matrix (b × e) a ℂ) :
    ((1:Mat b) ⊗ₖ Sᴴ)*(((1:Mat b) ⊗ₖ S)*Y) = Y := by
  rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,hs,
    one_kronecker_one,Matrix.one_mul]

#print axioms minimal_alignment
#print axioms project_left
#print axioms project_right
#print axioms project_nominal
end Phase.Operations
