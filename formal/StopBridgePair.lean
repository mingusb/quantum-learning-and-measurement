import StopBridgeLengths

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


open StopTail

theorem Block.evaluate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Block E) (child : Fin b.count → Layout E) (v : E) {q : ℕ → ℝ} {z : ℝ}
    (hq : IsLaw b.count q) (he : b.payoff child v q = z)
    (hu : ∀ p, IsLaw b.count p → b.payoff child v p ≤ z) :
    (Layout.node b child).value v = z := by
  apply le_antisymm
  · rw [Layout.bellman]
    exact hu _ (Layout.chosen b child v)
  · exact he.ge.trans (Layout.upper b child v hq)

namespace Repeat

variable (a b : ℕ) (ha : 0 < a) (hab : a < b)

def pairGrid (ha : 0 < a) (hab : a < b) : Grid 2 where
  b i := if i = 0 then 0 else if i = 1 then a else b
  origin := rfl
  step := by
    intro j hj
    interval_cases j
    · exact ha
    · exact hab

def remainder (ha : 0 < a) (hab : a < b) (i : Fin 2) : Layout ℝ :=
  if i.val = 0 then fixed b (ha.trans hab) .done else fixed a ha .done

def pair (ha : 0 < a) (hab : a < b) : Layout ℝ :=
  .node (block (pairGrid a b ha hab) (by decide)) (remainder a b ha hab)

def twoValue (a b : ℝ) := a ^ 2 + b ^ 2 + a * (b - a) / 2

def quarter (j : ℕ) : ℝ := if j = 0 then 3 / 4 else if j = 1 then 1 / 4 else 0

theorem quarter_law : IsLaw 2 quarter := by
  constructor
  · intro j hj
    interval_cases j <;> norm_num [quarter]
  · norm_num [sum_range_succ,quarter]

theorem quarter_amplitude : √(tail 2 quarter 1 / tail 2 quarter 0) = 1 / 2 := by
  rw [quarter_law.tail_zero]
  norm_num [tail, quarter,Real.sqrt_div]

theorem pair_payoff (ha : 0 < a) (hab : a < b) {q : ℕ → ℝ} (hq : IsLaw 2 q) :
    (block (pairGrid a b ha hab) (by decide)).payoff (remainder a b ha hab) 1 q =
      twoValue a b - 2 * (a : ℝ) * ((b : ℝ) - a) * (√(q 1) - 1 / 2)^2 := by
  erw [payoff (pairGrid a b ha hab) (by decide) (remainder a b ha hab) q]
  have ht : tail 2 q 1 = q 1 := by simp [tail]
  have hm : q 0 + q 1 = 1 := by simpa [sum_range_succ] using hq.mass
  have hs := Real.sq_sqrt (hq.nonneg 1 (by decide))
  have h0 : (remainder a b ha hab 0).value 1 = (b : ℝ)^2 := by
    simp [remainder, fixed_value, Layout.value]
  have h1 : (remainder a b ha hab 1).value 1 = (a : ℝ)^2 := by
    simp [remainder, fixed_value, Layout.value]
  simp only [Grid.J, Grid.width, sum_range_succ, sum_range_zero, zero_add, hq.tail_zero,
    Real.sqrt_one, ht, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, h0, h1, twoValue]
  norm_num [pairGrid]
  rw [show q 0 = 1 - q 1 by linarith]
  ring_nf
  rw [hs]
  ring

theorem pair_quarter (ha : 0 < a) (hab : a < b) :
    (block (pairGrid a b ha hab) (by decide)).payoff (remainder a b ha hab) 1 quarter =
      twoValue a b := by
  rw [pair_payoff a b ha hab quarter_law]
  norm_num [quarter, Real.sqrt_div]

theorem pair_value (ha : 0 < a) (hab : a < b) :
    (pair a b ha hab).value 1 = twoValue a b := by
  apply Block.evaluate _ _ _ quarter_law (pair_quarter a b ha hab)
  intro p hp
  rw [pair_payoff a b ha hab hp]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast hab.le))) (sq_nonneg _))

theorem pair_strict (ha : 0 < a) (hab : a < b) :
    (a : ℝ)^2 + (b : ℝ)^2 < (pair a b ha hab).value 1 := by
  rw [pair_value, twoValue]
  have hs : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  exact lt_add_of_pos_right _ (by positivity)

theorem pair_declared (ha : 0 < a) (hab : a < b) :
    (fixed a ha (fixed b (ha.trans hab) .done)).value 1 = (a : ℝ)^2 + (b : ℝ)^2 ∧
    (fixed b (ha.trans hab) (fixed a ha .done)).value 1 = (a : ℝ)^2 + (b : ℝ)^2 := by
  simp [fixed_value, Layout.value, add_comm]

theorem pair_maximizers (ha : 0 < a) (hab : a < b) {q : ℕ → ℝ} (hq : IsLaw 2 q) :
    (block (pairGrid a b ha hab) (by decide)).payoff (remainder a b ha hab) 1 q =
      (pair a b ha hab).value 1 ↔ q 1 = 1 / 4 := by
  rw [pair_payoff a b ha hab hq, pair_value]
  have hs : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  have ht : 0 < 2 * (a : ℝ) * ((b : ℝ) - a) := by positivity
  constructor
  · intro he
    have hz : (√(q 1) - 1 / 2)^2 = 0 :=
      (mul_eq_zero.mp (sub_eq_self.mp he)).resolve_left ht.ne'
    have hm := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have hn := Real.sq_sqrt (hq.nonneg 1 (by decide))
    rw [hm] at hn
    linarith
  · intro he
    norm_num [he,Real.sqrt_div]

theorem three_uses : (pair 1 2 (by decide) (by decide)).value 1 = 11 / 2 ∧
    (fixed 2 (by decide) (fixed 1 (by decide) .done)).value 1 = 5 ∧
    (fixed 1 (by decide) (fixed 2 (by decide) .done)).value 1 = 5 := by
  norm_num [pair_value,twoValue,fixed_value,Layout.value]

end Repeat

#print axioms Repeat.pair_payoff
#print axioms Repeat.pair_value
#print axioms Repeat.pair_strict
#print axioms Repeat.pair_declared
#print axioms Repeat.pair_maximizers
#print axioms Repeat.three_uses
end QuantumLearning.StopBridge
