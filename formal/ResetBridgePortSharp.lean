import ResetBridgePortRounding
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

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}
open Fit

variable {L : Set (List ℕ)} {l : List ℕ}
variable {R N M : ℕ} {ξ ε : ℝ} {Q : Eval n (Model V)}

lemma singleton_paths (hl : ∀ i ∈ l, 0 < i) (R : ℕ) : Paths R {l} (weight R l) := by
  intro q hq
  rw [Set.mem_singleton_iff.mp hq]
  exact ⟨hl,le_rfl⟩

lemma small_weight (hl : ∀ i ∈ l, 0 < i) (R : ℕ) :
    weight R l = 0 ∨ 1 ≤ weight R l := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a l =>
    have ha := hl a List.mem_cons_self
    have hm : 1 ≤ (a::l).sum := by simp only [List.sum_cons]; omega
    exact Or.inr ((show (1:ℝ) ≤ (a::l).sum by exact_mod_cast hm).trans
      ((le_max_left _ _).trans (two_costs R (a::l)).1))

theorem Rotor.list_rate (h : Rotor V F) (hv : traceless V) (hl : ∀ i ∈ l, 0 < i)
    (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/512) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    Sharp V {l} R ε ξ (weight R l) := by
  have hp := singleton_paths hl R
  rcases small_weight hl R with hz | hw
  · rw [hz] at hp ⊢
    exact without_paths hv hr he.le hξ.le hp
  refine sharp_of_bounds he (by linarith) hw
    (with_paths hv hr he hξ (by linarith) (by linarith) hp) ?_
  rintro N ⟨Q,hq,hs⟩
  have h1 := hs.required hq h.flag h (Set.mem_singleton l) hr he he' hξ'.le
  linarith only [h1,show 0 ≤ (N:ℝ) * ε^2 by positivity]

theorem Rotor.fixed_rate (h : Rotor V F) (hv : traceless V) (hk : 0 < k) (hm : k ≤ m)
    (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/512) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    Sharp V (capped m k) R ε ξ (m * max 1 ((k:ℝ)/R)) := by
  have hw : 1 ≤ (m:ℝ) * max 1 ((k:ℝ)/R) := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ m by omega)) (le_max_left _ _)
  refine sharp_of_bounds he (by linarith) hw
    (with_paths hv hr he hξ (by linarith) (by linarith) (fixed_upper R m k)) ?_
  rintro N ⟨Q,hq,hs⟩
  exact hs.fixed hq h.flag h hk hm hr he he' hξ'.le

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.small_weight
#print axioms QuantumLearning.Reset.Reuse.Compete.Rotor.list_rate
#print axioms QuantumLearning.Reset.Reuse.Compete.Rotor.fixed_rate
