import ResetBridgeObstructSigns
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

theorem linear_fourth (a : Fin k → ℝ) :
    fair (fun y => linear a y ^ 4) ≤ 3 * energy a ^ 2 := by
  induction k with
  | zero => simp [fair_zero,linear,energy]
  | succ k ih =>
    rw [fair_step,energy_step]
    calc
      _ = fair (fun y => a 0 ^ 4 +
          6 * a 0 ^ 2 * linear (rest a) y ^ 2 + linear (rest a) y ^ 4) := by
        congr 1
        funext y
        simp only [linear_step,sign,Bool.false_eq_true,↓reduceIte]
        ring
      _ ≤ _ := by
        rw [fair_add,fair_add,fair_const,fair_mul,linear_variance]
        linarith only [ih (rest a),show 0 ≤ a 0 ^ 4 by positivity]

lemma interpolate_lower (f : Word k → ℝ) :
    (fair (fun y => f y^2))^4 ≤
      (fair (fun y => |f y|))^2 * (fair (fun y => f y^2) * fair (fun y => f y^4)) := by
  have ha := fair_cs (fun y => √|f y|) (fun y => √|f y| * |f y|)
  have hb := fair_cs (fun y => |f y|) (fun y => |f y|^2)
  simp only [← mul_assoc, ← sq,Real.sq_sqrt (abs_nonneg _),mul_pow,sq_abs] at ha
  simp only [sq_abs,← pow_mul,show 2*2=4 by decide] at hb
  have h : 0 ≤ fair (fun y => f y ^ 2) := fair_nonneg fun _ => sq_nonneg _
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) ha 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem linear_abs (a : Fin k → ℝ) :
    √(energy a / 3) ≤ fair (fun y => |linear a y|) := by
  rw [Real.sqrt_le_iff]
  refine ⟨fair_nonneg fun _ => abs_nonneg _,?_⟩
  have h := interpolate_lower (linear a)
  rw [linear_variance] at h
  rcases (energy_nonneg a).eq_or_lt with h0 | hp
  · rw [← h0,zero_div]
    exact sq_nonneg _
  have hh := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (linear_fourth a) hp.le) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ (show 0 < 3 * energy a^3 by positivity)
  linarith only [hh]

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.linear_fourth
#print axioms QuantumLearning.Reset.Reuse.Compete.interpolate_lower
#print axioms QuantumLearning.Reset.Reuse.Compete.linear_abs
