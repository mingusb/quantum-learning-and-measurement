import ResetBridgeObstructRotor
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

lemma small_angle (ht : 0 < t) (he : 0 < ε) (he' : ε ≤ 1/512) :
    t * (32*ε/√t)^2 ≤ 1/128 ∧ 2*ε < √t * |32*ε/√t| / 10 := by
  constructor
  · rw [div_pow, Real.sq_sqrt ht.le,mul_div_cancel₀ _ ht.ne']
    have hh := pow_le_pow_left₀ he.le he' 2
    linarith only [hh]
  · rw [abs_of_pos (by positivity),mul_div_cancel₀ _ (by positivity : √t ≠ 0)]
    linarith

omit [Nonempty n] in
theorem Strategy.second_cost {P : Eval n (Model V)} (hp : Strategy V R (Model V) N P)
    (hs : Success V L ε ξ P) (h : Rotor V F) (hl : l ∈ L)
    (he : 0 < ε) (he' : ε ≤ 1/512) (hξ : ξ ≤ 1/2) :
    (1-2*ξ)^2 * squares l ≤ 1024 * N * R * ε^2 := by
  rcases (squares_nonneg l).eq_or_lt with hz | hz
  · rw [← hz,mul_zero]
    positivity
  obtain ⟨ht,hg⟩ := small_angle hz he he'
  have h1 := hp.phase_cost hs h.toHarmonic (hg.trans_le (h.gap hl ht)) hξ
  rw [div_pow, Real.sq_sqrt hz.le, ← mul_div_assoc] at h1
  exact ((le_div_iff₀ hz).mp h1).trans_eq (by ring)

omit [Nonempty n] in
theorem Strategy.required {P : Eval n (Model V)} (hp : Strategy V R (Model V) N P)
    (hs : Success V L ε ξ P) (ha : Flag V A B) (hf : Rotor V F) (hl : l ∈ L)
    (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/512) (hξ : ξ ≤ 1/2) :
    (1-2*ξ)^2 * weight R l ≤ 4096 * N * ε^2 := by
  have h1 := hp.first_cost hs ha hl he (by linarith) hξ
  have h2 := hp.second_cost hs hf hl he he' hξ
  have hb : (1-2*ξ)^2 * (squares l / R) ≤ 2048 * N * ε^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (R:ℝ))]
    linarith only [h2,show 0 ≤ (N:ℝ) * R * ε^2 by positivity]
  refine (mul_le_mul_of_nonneg_left (two_costs R l).2 (sq_nonneg _)).trans ?_
  change (1-2*ξ)^2 * (2 * max (l.sum:ℝ) (squares l / R)) ≤ _
  rcases le_total (l.sum:ℝ) (squares l / R) with hm | hm
  · rw [max_eq_right hm]
    linarith only [hb]
  · rw [max_eq_left hm]
    linarith only [h1]

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.small_angle
#print axioms QuantumLearning.Reset.Reuse.Compete.Strategy.second_cost
#print axioms QuantumLearning.Reset.Reuse.Compete.Strategy.required
