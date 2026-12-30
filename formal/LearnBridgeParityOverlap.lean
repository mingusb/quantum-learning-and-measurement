import LearnBridgeSignedPath

/-!
# Even and odd overlaps of the signed displacements
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

open QuantumLearning.Stationary.Dual

namespace Path

variable (u v : Path ι) (P : Spectrum ι M) (g : ι → ℝ)

def contrast (odd : Bool) :=
  (∑ j, ∑ k, parity odd j * parity odd k * (u.flip j).visibility (v.flip k) P g) / 4

theorem contrast_swap (odd : Bool) :
    v.contrast u P g odd = conj (u.contrast v P g odd) := by
  rw [contrast,contrast,sum_comm,map_div₀]
  simp only [map_sum,map_mul,parity_conj,← visible_swap,map_ofNat]
  exact congrArg (· / (4:ℂ))
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (parity _ _) (parity _ _)])

theorem even_formula :
    u.contrast v P g false = u.common v P g * Complex.cosh (u.dot v P g) := by
  simp only [contrast,Fintype.sum_bool,visibility_flip,parity,polarity,
    Bool.false_eq_true,↓reduceIte,neg_mul,mul_neg,one_mul,mul_one,neg_neg,Complex.cosh]
  ring

theorem odd_formula :
    u.contrast v P g true = u.common v P g * Complex.sinh (u.dot v P g) := by
  simp only [contrast,Fintype.sum_bool,visibility_flip,parity,polarity,
    Bool.false_eq_true,↓reduceIte,neg_mul,mul_neg,one_mul,mul_one,neg_neg,Complex.sinh]
  ring

theorem diag_dot : u.dot u P g = ((‖u.shift P g‖^2 : ℝ) : ℂ) := by
  rw [dot,inner_self_eq_norm_sq_to_K]
  norm_cast

theorem common_self : u.common u P g = Complex.exp (-u.dot u P g) := by
  rw [common,dot,← u.corner_split,phase]
  congr 1
  ring

def oddMass := (1 - Real.exp (-2 * ‖u.shift P g‖^2)) / 2

theorem odd_diag : u.contrast u P g true = (u.oddMass P g : ℂ) := by
  rw [odd_formula,u.common_self,Complex.sinh,oddMass,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,
    ← u.diag_dot,mul_div_assoc',mul_sub,← Complex.exp_add,← Complex.exp_add,neg_add_cancel,
    Complex.exp_zero,show -(u.dot u P g) + -u.dot u P g = -2 * u.dot u P g by ring]

theorem even_diag : u.contrast u P g false = 1 - (u.oddMass P g : ℂ) := by
  rw [← u.odd_diag,even_formula,odd_formula,u.common_self,Complex.sinh,Complex.cosh]
  have he : Complex.exp (-u.dot u P g) * Complex.exp (u.dot u P g) = 1 := by
    rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  linear_combination he

#print axioms contrast_swap
#print axioms odd_formula
#print axioms even_formula
#print axioms odd_diag

end Path
end Wick
end QuantumLearning.Stationary
