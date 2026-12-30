import OrderDerivative
import ResetBridgeCombStack

/-!
# A final measurement on a laboratory output of any dimension
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

open QuantumLearning.CombFactor
open scoped Matrix.Norms.L2Operator

variable {n k r Ω : Type} [Fintype n] [Fintype k] [Fintype Ω] [Fintype r]

theorem square_factor [DecidableEq n] {M : Mat n} (h : M.PosSemidef) :
    ∃ L : Mat n, Lᴴ*L = M := by
  obtain ⟨S,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [star_eq_conjTranspose] at e
  exact ⟨S,e.symm⟩

def listMatrix (K : Ω → Matrix r n ℂ) : Matrix (Ω × r) n ℂ :=
  Matrix.of fun i j => K i.1 i.2 j

omit [Fintype n] in
theorem list_gram (K : Ω → Matrix r n ℂ) :
    (listMatrix K)ᴴ * listMatrix K = ∑ i, (K i)ᴴ * K i := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
    Fintype.sum_prod_type,listMatrix,Matrix.of_apply]

omit [Fintype n] [Fintype r] [Fintype Ω] in
theorem list_action (K : Ω → Matrix r k ℂ) (B : Matrix k n ℂ) :
    listMatrix K * B = listMatrix (fun y => K y * B) := rfl

def splitRows (K : Matrix (Ω × r) k ℂ) (y : Ω) : Matrix r k ℂ :=
  Matrix.of fun i j => K (y,i) j

omit [Fintype n] [Fintype Ω] [Fintype r] in
theorem split_action (U : Matrix (Ω × r) k ℂ) (B : Matrix k n ℂ)
    (Y : Ω → Matrix r n ℂ) (h : U * B = listMatrix Y) (y : Ω) :
    splitRows U y * B = Y y := by
  change splitRows (U * B) y = Y y
  rw [h]
  rfl

theorem detector_pad [Nonempty Ω] [DecidableEq k] :
    ∃ R : Matrix (Ω × (n ⊕ k)) k ℂ, Isometric R := by
  classical
  obtain ⟨D,hD⟩ := QuantumLearning.Reset.Ports.pad (D:=Ω) (n:=k)
  let K := fun y => Matrix.fromRows (0 : Matrix n k ℂ) (splitRows D y)
  refine ⟨listMatrix K,?_⟩
  rw [Isometric,list_gram]
  simp only [K,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows,conjTranspose_zero,Matrix.zero_mul,zero_add, ← list_gram]
  exact hD

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.square_factor
#print axioms Phase.ThreeCalls.list_gram
#print axioms Phase.ThreeCalls.list_action
#print axioms Phase.ThreeCalls.split_action
#print axioms Phase.ThreeCalls.detector_pad

