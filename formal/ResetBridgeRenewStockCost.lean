import ResetBridgeRenewPrices
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}
open Prices Declared
variable {u : Prices.Tree} {a : Choices} {c : ℕ → Prices.Tree} {q : ℕ → ℝ}
  {p : Fin m → ℝ} {B : Multiset ℕ}

def boundedCost (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (R : ℕ)
    (ε ξ lo hi : ℝ) : Prop :=
  0 < declaredCalls V L R ε ξ ∧
    lo ≤ classicalCalls V L R ε ξ / declaredCalls V L R ε ξ ∧
    classicalCalls V L R ε ξ / declaredCalls V L R ε ξ ≤
      stoppedCalls V L R ε ξ / declaredCalls V L R ε ξ ∧
    stoppedCalls V L R ε ξ / declaredCalls V L R ε ξ ≤ hi

theorem compare (hv : traceless V) (h : Rotor V M) (hl : Schedules m L) (hm : 0 < m)
    (hr : 0 < R) (he : 0 < ε) (hs : ε ≤ 1/512) (hξ : 0 < ξ) (hξ' : ξ < 1/2)
    {lo hi : ℝ}
    (hlow : lo ≤ lowerFactor ξ / upperFactor V ξ * (price m R L / declaredPrice m R L))
    (hhigh : ceilingFactor V ξ / lowerFactor ξ * (price m R L / declaredPrice m R L) ≤ hi) :
    boundedCost V L R ε ξ lo hi := by
  have hd := declared_rate hv h hl hr he hs hξ hξ'
  have ht := stop_rate hv h hl hr he (by linarith) hξ hξ'
  have hp : 0 < declaredPrice m R L := (Nat.cast_pos.mpr hm).trans_le (price_order hl R).1
  obtain ⟨ha,hb,hc,hd⟩ := cost_comparison hd ht hp (hp.trans_le (price_order hl R).2) he hξ'
  exact ⟨ha,hlow.trans hb,hc,hd.trans hhigh⟩

theorem sharp_cost (hv : traceless V) (h : Rotor V M) (hm : 2 ≤ m)
    (he : 0 < ε) (hs : ε ≤ 1/512) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    boundedCost V (permutations (sharpStock m)) 1 ε ξ
      (lowerFactor ξ / upperFactor V ξ * (Real.log m / 8 - 15/4))
      (ceilingFactor V ξ / lowerFactor ξ * (Real.log m/4 + 15/2)) := by
  have hl := legal_stock (sharp_positive hm) (sharp_sum m)
  exact compare hv h hl (by omega) (by decide) he hs hξ hξ'
    (mul_le_mul_of_nonneg_left (stock_ratio hm).1
      (div_nonneg (lower_positive hξ').le (upper_positive _ _).le))
    (mul_le_mul_of_nonneg_left ((stock_ratio hm).2 1 (by decide))
      (div_nonneg (ceiling_positive _ _).le (lower_positive hξ').le))

theorem fixed_cost (hv : traceless V) (h : Rotor V M) (hm : 2 ≤ m)
    (hb : Positive B) (hw : B.sum = m) (hr : 0 < R)
    (he : 0 < ε) (hs : ε ≤ 1/512) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    boundedCost V (permutations B) R ε ξ
      (lowerFactor ξ / upperFactor V ξ)
      (ceilingFactor V ξ / lowerFactor ξ * (Real.log m/4 + 15/2)) := by
  have hl := legal_stock hb hw
  have hp : 0 < m := by omega
  have hd : 0 < declaredPrice m R (permutations B) :=
    (Nat.cast_pos.mpr hp).trans_le (price_order hl R).1
  refine compare hv h hl hp hr he hs hξ hξ' ?_ ?_
  · exact le_mul_of_one_le_right (div_nonneg (lower_positive hξ').le (upper_positive _ _).le)
      ((one_le_div hd).mpr (price_order hl R).2)
  exact mul_le_mul_of_nonneg_left
    ((gain_upper hl hp hr).trans ((fixed_bound hb hw).trans (by
      linarith only [(abs_le.mp (fixed_sharp hm)).2])))
    (div_nonneg (ceiling_positive _ _).le (lower_positive hξ').le)

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.compare
#print axioms QuantumLearning.Reset.Renewal.sharp_cost
#print axioms QuantumLearning.Reset.Renewal.fixed_cost
