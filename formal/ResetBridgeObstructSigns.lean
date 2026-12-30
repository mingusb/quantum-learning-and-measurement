import ResetBridgeObstructFair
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

def sign (b : Bool) : ℝ := if b then 1 else -1

def energy (a : Fin k → ℝ) := ∑ i, a i^2

def linear (a : Fin k → ℝ) (y : Word k) := ∑ i, a i * sign (y i)

def likelihood (a : Fin k → ℝ) (y : Word k) := ∏ i, (1 + a i * sign (y i))

def rest (a : Fin (k+1) → ℝ) (i : Fin k) := a i.succ

lemma energy_nonneg (a : Fin k → ℝ) : 0 ≤ energy a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma energy_step (a : Fin (k+1) → ℝ) : energy a = a 0^2 + energy (rest a) :=
  Fin.sum_univ_succ _

lemma linear_step (a : Fin (k+1) → ℝ) (b : Bool) (y : Word k) :
    linear a (ahead b y) = a 0 * sign b + linear (rest a) y := by
  rw [linear,Fin.sum_univ_succ]
  simp only [ahead,Fin.cons_zero,Fin.cons_succ]
  rfl

lemma likelihood_step (a : Fin (k+1) → ℝ) (b : Bool) (y : Word k) :
    likelihood a (ahead b y) = (1 + a 0 * sign b) * likelihood (rest a) y := by
  rw [likelihood,Fin.prod_univ_succ]
  simp only [ahead,Fin.cons_zero,Fin.cons_succ]
  rfl

theorem linear_center (a : Fin k → ℝ) : fair (linear a) = 0 := by
  induction k with
  | zero => simp [fair_zero,linear]
  | succ k ih =>
    rw [fair_step,← ih (rest a)]
    congr 1
    funext y
    simp only [linear_step,sign, Bool.false_eq_true,↓reduceIte]
    ring

theorem linear_variance (a : Fin k → ℝ) :
    fair (fun y => linear a y ^ 2) = energy a := by
  induction k with
  | zero => simp [fair_zero,linear,energy]
  | succ k ih =>
    rw [fair_step,energy_step,← ih (rest a)]
    conv_rhs => lhs; rw [← fair_const k (a 0 ^ 2)]
    rw [← fair_add]
    congr 1
    funext y
    simp only [linear_step,sign,Bool.false_eq_true,↓reduceIte]
    ring

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.linear_center
#print axioms QuantumLearning.Reset.Reuse.Compete.linear_variance
