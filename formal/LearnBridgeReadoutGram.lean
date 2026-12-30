import LearnBridgeReadoutSetup
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-!
# Positivity of the coherent-vector kernel on every finite family
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open InnerProductSpace

namespace Readout

variable {G : ℝ} {P Q : Spectrum ι M}
  {α : Type} [Fintype α]

open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (v : α → H) (w : α → ℂ)

def gramPower (n : ℕ) : Matrix α α ℂ :=
  Matrix.of fun i j => (inner ℂ (v i) (v j)) ^ n

omit [Fintype α] in
theorem gramPower_pos (n : ℕ) : (gramPower v n).PosSemidef := by
  induction n with
  | zero =>
    have h : gramPower v 0 = Matrix.gram ℂ (fun _ => (1:ℂ)) := by
      ext i j
      simp [gramPower,Matrix.gram_apply]
    rw [h]
    exact Matrix.posSemidef_gram _ _
  | succ n ih =>
    have h : gramPower v (n+1) = (gramPower v n).hadamard (Matrix.gram ℂ v) := by
      ext i j
      simp [gramPower,Matrix.gram_apply,pow_succ]
    rw [h]
    exact ih.hadamard (Matrix.posSemidef_gram _ _)

theorem power_pos (n : ℕ) : 0 ≤ ∑ i, ∑ j, conj (w i) * w j *
    (inner ℂ (v i) (v j)) ^ n := by
  refine ((gramPower_pos v n).dotProduct_mulVec_nonneg w).trans_eq ?_
  simp only [dotProduct,Matrix.mulVec_apply,gramPower,Matrix.row,mul_sum,Matrix.of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change conj (w i) * _ = _
  ring

theorem exp_pos : 0 ≤ ∑ i, ∑ j, conj (w i) * w j *
    Complex.exp (inner ℂ (v i) (v j)) := by
  let f (i j : α) (n : ℕ) := conj (w i) * w j *
    ((inner ℂ (v i) (v j))^n / (n.factorial : ℂ))
  let a (i j : α) := conj (w i) * w j * Complex.exp (inner ℂ (v i) (v j))
  have hh (i j : α) : HasSum (f i j) (a i j) := by
    dsimp only [a]
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (inner ℂ (v i) (v j))).mul_left (conj (w i)*w j)
  have he (i : α) : HasSum (fun n => ∑ j, f i j n) (∑ j, a i j) :=
    hasSum_sum (s := univ) (f := f i) (a := a i) (fun j _ => hh i j)
  refine HasSum.nonneg ?_ (hasSum_sum (s := univ)
    (f := fun i n => ∑ j, f i j n) (a := fun i => ∑ j, a i j) (fun i _ => he i))
  intro n
  simp only [f,← mul_div_assoc,← sum_div]
  exact div_nonneg (power_pos v w n) (Nat.cast_nonneg _)

#print axioms power_pos
#print axioms exp_pos

end Readout
end Wick
end QuantumLearning.Stationary
