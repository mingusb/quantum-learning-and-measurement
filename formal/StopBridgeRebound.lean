import StopBridgeTransfer

open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {r : ℕ}

def restart (x : E) (M : Mat F) (u : F) : Matrix E F ℂ :=
  Matrix.of fun i j => if i = x then M u j else 0

omit [DecidableEq F] in
theorem restart_sum (x : E) (M : Mat F) :
    ∑ u, (restart x M u)ᴴ * restart x M u = Mᴴ * M := by
  ext i j
  simp [Matrix.sum_apply,restart,Matrix.mul_apply]

omit [Fintype E] [DecidableEq F] in
theorem restart_state (x : E) (M : Mat F) (u : F) (v : F → ℂ) :
    restart x M u *ᵥ v = (M *ᵥ v) u • (fun i => (basis x i : ℂ)) := by
  funext i
  by_cases hi : i = x <;> simp [restart,Matrix.mulVec,dotProduct,basis,hi]

def lost (W : Matrix F E ℂ) : Mat F := 1 - W * Wᴴ

theorem lost_gram {W : Matrix F E ℂ} (hw : Wᴴ * W = 1) :
    (lost W)ᴴ * lost W = 1 - W * Wᴴ := by
  have h : (lost W)ᴴ = lost W := by simp [lost]
  rw [h,lost,sub_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,Matrix.mul_assoc W Wᴴ,
    ← Matrix.mul_assoc Wᴴ W Wᴴ,hw,Matrix.one_mul]
  abel

def rebound (x : E) (W : Matrix F E ℂ) : Option F → Matrix E F ℂ
  | none => Wᴴ
  | some u => restart x (lost W) u

theorem rebound_complete (x : E) {W : Matrix F E ℂ} (hw : Wᴴ * W = 1) :
    ∑ u, (rebound x W u)ᴴ * rebound x W u = 1 := by
  simp only [Fintype.sum_option,rebound,conjTranspose_conjTranspose,restart_sum,lost_gram hw,
    add_sub_cancel]

omit [DecidableEq E] [DecidableEq F] in
theorem rawMass_gram (M : Matrix F E ℂ) (v : E → ℂ) :
    (rawMass (M *ᵥ v) : ℂ) = star v ⬝ᵥ (Mᴴ * M) *ᵥ v := by
  rw [rawMass_as_dot,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]

omit [DecidableEq F] in
theorem rawMass_isometry {M : Matrix F E ℂ} (hm : Mᴴ * M = 1) (v : E → ℂ) :
    rawMass (M *ᵥ v) = rawMass v := by
  apply Complex.ofReal_injective
  rw [rawMass_gram,hm,Matrix.one_mulVec,rawMass_as_dot]

theorem lost_mass {W : Matrix F E ℂ} (hw : Wᴴ * W = 1) (v : F → ℂ) :
    rawMass (lost W *ᵥ v) = rawMass v - rawMass (Wᴴ *ᵥ v) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,rawMass_gram,rawMass_gram,lost_gram hw,conjTranspose_conjTranspose,
    Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,rawMass_as_dot]

theorem rebound_mass (x : E) {W : Matrix F E ℂ} (hw : Wᴴ * W = 1)
    (v : F → ℂ) {T : Type} (R : Matrix T E ℂ) (y : T) :
    (∑ u, ‖(R *ᵥ (rebound x W u *ᵥ v)) y‖^2) =
    ‖(R *ᵥ Wᴴ *ᵥ v) y‖^2 + (rawMass v - rawMass (Wᴴ *ᵥ v)) *
      ‖(R *ᵥ fun i => (basis x i : ℂ)) y‖^2 := by
  rw [Fintype.sum_option,← lost_mass hw v,rawMass,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  simp only [rebound,restart_state,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,norm_mul,
    mul_pow]
 
#print axioms rebound_complete
#print axioms rebound_mass
end Phase.UnitaryMemory
