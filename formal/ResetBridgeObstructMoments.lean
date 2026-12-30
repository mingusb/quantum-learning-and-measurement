import ResetBridgeObstructFourth
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]
variable {f g : Word k → ℝ} {a₀ : Fin k → ℝ}

lemma likelihood_mass (a : Fin k → ℝ) : fair (likelihood a) = 1 := by
  induction k with
  | zero => simp [fair_zero,likelihood]
  | succ k ih =>
    rw [fair_step,← ih (rest a)]
    congr 1
    funext y
    simp only [likelihood_step,sign,Bool.false_eq_true,↓reduceIte]
    ring

theorem mixed_moment (a : Fin k → ℝ) :
    fair (fun y => likelihood a y * linear a y) = energy a := by
  induction k with
  | zero => simp [fair_zero,linear,energy]
  | succ k ih =>
    rw [fair_step,energy_step]
    calc
      _ = fair (fun y => a 0 ^ 2 * likelihood (rest a) y +
          likelihood (rest a) y * linear (rest a) y) := by
        congr 1
        funext y
        simp only [likelihood_step,linear_step,sign,Bool.false_eq_true,↓reduceIte]
        ring
      _ = _ := by rw [fair_add,fair_mul,likelihood_mass,ih,mul_one]

theorem square_moment (a : Fin k → ℝ) :
    fair (fun y => likelihood a y ^ 2) = ∏ i, (1 + a i ^ 2) := by
  induction k with
  | zero => simp [fair_zero,likelihood]
  | succ k ih =>
    rw [fair_step,Fin.prod_univ_succ]
    calc
      _ = fair (fun y => (1 + a 0 ^ 2) * likelihood (rest a) y ^ 2) := by
        congr 1
        funext y
        simp only [likelihood_step,sign,Bool.false_eq_true,↓reduceIte]
        ring
      _ = _ := by rw [fair_mul,ih]; rfl

theorem likelihood_square (a : Fin k → ℝ) :
    fair (fun y => likelihood a y ^ 2) ≤ Real.exp (energy a) := by
  rw [square_moment,energy,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  rw [add_comm]
  exact Real.add_one_le_exp _

def remnant (a : Fin k → ℝ) (y : Word k) := likelihood a y - 1 - linear a y

theorem tail_square (a : Fin k → ℝ) :
    fair (fun y => remnant a y ^ 2) ≤ Real.exp (energy a) - 1 - energy a := by
  calc
    _ = fair (fun y => likelihood a y ^ 2 + 1 + linear a y ^ 2 -
        2 * likelihood a y - 2 * (likelihood a y * linear a y) + 2 * linear a y) := by
      congr 1
      funext y
      unfold remnant
      ring
    _ ≤ _ := by
      rw [fair_add, fair_sub, fair_sub, fair_add, fair_add, fair_const, linear_variance,
        fair_mul, fair_mul, fair_mul, likelihood_mass, mixed_moment, linear_center]
      linarith only [likelihood_square a]

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.mixed_moment
#print axioms QuantumLearning.Reset.Reuse.Compete.square_moment
#print axioms QuantumLearning.Reset.Reuse.Compete.tail_square
