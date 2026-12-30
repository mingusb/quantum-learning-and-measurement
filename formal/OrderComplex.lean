import OrderRational

/-!
# Transferring the eight-by-eight certificates to complex amplitudes
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

abbrev CM := Matrix (Fin 8) (Fin 8) ℂ

def toC (M : QMatrix) : CM := M.map (Rat.castHom ℂ)

theorem toC_apply (M : QMatrix) (i j : Fin 8) : toC M i j = (M i j : ℂ) := rfl

theorem toC_mul (M N : QMatrix) : toC (M*N) = toC M * toC N := Matrix.map_mul

theorem toC_one : toC 1 = 1 := Matrix.map_one _ (map_zero (Rat.castHom ℂ)) (map_one _)

theorem toC_sub (M N : QMatrix) : toC (M-N) = toC M - toC N :=
  Matrix.map_sub _ (map_sub (Rat.castHom ℂ)) M N

theorem toC_neg (M : QMatrix) : toC (-M) = -toC M :=
  Matrix.map_neg _ (map_neg (Rat.castHom ℂ)) M

theorem toC_adj (M : QMatrix) : toC Mᵀ = (toC M)ᴴ := by
  ext i j
  simp [toC_apply]

theorem toC_four (M : QMatrix) : toC ((4 : ℚ) • M) = (4 : ℂ) • toC M := by
  ext i j
  simp [toC_apply]

theorem toC_diag (d : Fin 8 → ℚ) :
    toC (diagonal d) = diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [toC_apply,h]

theorem toC_pos {d : Fin 8 → ℚ} (h : ∀ i, 0 < d i) :
    (toC (diagonal d)).PosDef := by
  rw [toC_diag]
  apply PosDef.diagonal
  intro i
  rw [← Complex.ofReal_ratCast]
  exact_mod_cast h i

theorem factor_positive {C M L W : QMatrix} {d : Fin 8 → ℚ}
    (h : ∀ i, 0 < d i) (hi : L*W = 1)
    (hl : L*diagonal d = M) (hm : M*Lᵀ = C) :
    (toC C).PosDef := by
  have inv := congrArg toC hi
  rw [toC_mul,toC_one] at inv
  rw [← hm, ← hl, toC_mul, toC_mul, toC_adj]
  apply (toC_pos h).mul_mul_conjTranspose_same
  intro v w hv
  have e := congrArg (fun x : Fin 8 → ℂ => x ᵥ* toC W) hv
  change (v ᵥ* toC L) ᵥ* toC W = (w ᵥ* toC L) ᵥ* toC W at e
  rwa [vecMul_vecMul, vecMul_vecMul, inv, vecMul_one, vecMul_one] at e

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.toC_apply
#print axioms Phase.ThreeCalls.toC_mul
#print axioms Phase.ThreeCalls.toC_one
#print axioms Phase.ThreeCalls.toC_sub
#print axioms Phase.ThreeCalls.toC_neg
#print axioms Phase.ThreeCalls.toC_adj
#print axioms Phase.ThreeCalls.toC_four
#print axioms Phase.ThreeCalls.toC_diag
#print axioms Phase.ThreeCalls.toC_pos
#print axioms Phase.ThreeCalls.factor_positive

