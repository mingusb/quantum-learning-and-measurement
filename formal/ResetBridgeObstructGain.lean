import ResetBridgeObstructMoments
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

def biased (a : Fin k → ℝ) := product (fun i => (1 + a i)/2)

def detect (a : Fin k → ℝ) (y : Word k) : ℝ := if 1 ≤ likelihood a y then 1 else 0

def gain (a : Fin k → ℝ) := fair (fun y => |likelihood a y - 1|) / 2

lemma detect_unit (a : Fin k → ℝ) (y : Word k) : detect a y ∈ Set.Icc (0:ℝ) 1 := by
  unfold detect
  split <;> simp

lemma bit_sign (u : ℝ) (b : Bool) : bit ((1+u)/2) b = 1/2 * (1 + u * sign b) := by
  cases b <;> simp only [bit,sign,Bool.false_eq_true,↓reduceIte] <;> ring

lemma biased_likelihood (a : Fin k → ℝ) (y : Word k) :
    biased a y = (1/2)^k * likelihood a y := by
  simp only [biased,product,bit_sign,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,likelihood]

lemma uniform_word (y : Word k) : product (fun _ => 1/2) y = (1/2)^k := by
  have he (b : Bool) : bit (1/2) b = 1/2 := by cases b <;> norm_num [bit]
  simp only [product,he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma gain_identity (a : Fin k → ℝ) :
    Compete.average (biased a) (detect a) -
    Compete.average (product (fun _ => 1/2)) (detect a) = gain a := by
  have he (y : Word k) :
      likelihood a y * detect a y - detect a y =
        (|likelihood a y - 1| + (likelihood a y - 1)) / 2 := by
    unfold detect
    split
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  calc
    _ = fair (fun y => likelihood a y * detect a y - detect a y) := by
      rw [Compete.average,Compete.average,← Finset.sum_sub_distrib, fair,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [biased_likelihood,uniform_word]
      ring
    _ = fair (fun y => (1/2) * (|likelihood a y - 1| + (likelihood a y - 1))) := by
      congr 1
      funext y
      rw [he]
      ring
    _ = _ := by
      rw [fair_mul,fair_add,fair_sub,likelihood_mass,fair_const,gain]
      ring

theorem gain_lower (a : Fin k → ℝ) :
    (√(energy a / 3) - √(Real.exp (energy a) - 1 - energy a)) / 2 ≤ gain a := by
  have h1 : fair (fun y => |remnant a y|) ≤ √(Real.exp (energy a) - 1 - energy a) := by
    apply Real.le_sqrt_of_sq_le
    have h := fair_sq (fun y => |remnant a y|)
    simp only [sq_abs] at h
    exact h.trans (tail_square a)
  have h2 : fair (fun y => |linear a y|) ≤
      fair (fun y => |likelihood a y - 1|) + fair (fun y => |remnant a y|) := by
    rw [← fair_add]
    apply fair_mono
    intro y
    refine le_trans ?_ (abs_sub _ _)
    rw [remnant,sub_sub_cancel]
  rw [gain]
  linarith only [linear_abs a,h1,h2]

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.gain_identity
#print axioms QuantumLearning.Reset.Reuse.Compete.gain_lower
