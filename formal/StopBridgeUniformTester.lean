import StopBridgeSensitivity
import EchoPowers
import WordFamilyTensor
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

namespace Uniform
variable [Nonempty D]

def probe (D : Type) [Fintype D] : Mat D :=
  Matrix.of fun _ _ => (Fintype.card D : ℂ)⁻¹

def vector (D : Type) [Fintype D] : D × D → ℂ :=
  fun _ => (Fintype.card D : ℂ)⁻¹

def effect (D : Type) [Fintype D] : Mat (D × D) :=
  vecMulVec (vector D) (star (vector D))

def tester (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) (accept : Bool) :
    Mat (Slots n D) :=
  if accept then copies n (effect D) else
    copies n (carry D (probe D)) - copies n (effect D)

omit [DecidableEq D] in
theorem card : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

omit [DecidableEq D] in
theorem trace_one : (probe D).trace = 1 := by
  simp only [probe,Matrix.trace,diag_apply,of_apply,sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ card

omit [DecidableEq D] [Nonempty D] in
theorem adjoint : (probe D)ᴴ = probe D := by
  ext; simp [probe]

omit [DecidableEq D] in
theorem idem : probe D * probe D = probe D := by
  ext
  simp only [probe,Matrix.mul_apply,of_apply,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ card,one_mul]

omit [DecidableEq D] in
theorem positive : (probe D).PosSemidef := by
  simpa only [adjoint,idem] using posSemidef_conjTranspose_mul_self (probe D)

theorem complement : ((1 : Mat D) - probe D).PosSemidef := by
  have hx := posSemidef_conjTranspose_mul_self ((1:Mat D) - probe D)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,adjoint,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,idem,sub_self,sub_zero] at hx
  exact hx

omit [DecidableEq D] [Nonempty D] in
theorem effect_pos : (effect D).PosSemidef := posSemidef_vecMulVec_self_star _

theorem majorant : effect D ≤ carry D (probe D) := by
  apply Matrix.le_iff.mpr
  have he : carry D (probe D) - effect D = ((1:Mat D) - probe D) ⊗ₖ probe D := by
    ext i j
    simp only [carry,effect,kroneckerMap_apply,Matrix.sub_apply,sub_mul,
      vecMulVec_apply,vector,probe,of_apply,Pi.star_apply,Complex.star_def,
      map_inv₀,map_natCast]
  rw [he]
  exact (complement (D:=D)).kronecker (positive (D:=D))

#print axioms majorant
#print axioms trace_one
end Uniform
end Phase.Certification.Integrated
