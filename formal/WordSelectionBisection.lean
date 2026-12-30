import WordBinaryGrid

/-!
# Geometric bisection with a linear optimization routine
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {A : Type*}

structure Scheme (A : Type*) where
  x : A → ℝ
  cost : A → ℝ
  ask : ℝ → A
  nonneg : ∀ a, 0 ≤ cost a
  start : 0 ≤ x (ask 0)

variable (P : Scheme A)

def Scheme.ratio (a : A) : ℝ := P.x a / (1 + P.cost a)

lemma Scheme.denom (a : A) : 0 < 1 + P.cost a := by linarith [P.nonneg a]

lemma Scheme.test (q : ℝ) (a : A) : q ≤ P.ratio a ↔ q ≤ P.x a - q * P.cost a := by
  rw [Scheme.ratio, le_div_iff₀ (P.denom a)]
  constructor <;> intro <;> linarith

def factor (s : ℕ) : ℝ := (129 / 128 : ℝ)^(2^s)

lemma factor_ge (s : ℕ) : 1 ≤ factor s :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 129 / 128)

lemma factor_succ (s : ℕ) : factor (s+1) = factor s * factor s := by
  rw [factor, factor, pow_succ, pow_mul, sq]

def Scheme.run : ℕ → A → A
  | 0, a => a
  | s+1, a =>
    let q := factor s * P.ratio a
    let b := P.ask q
    run s (if q ≤ P.ratio b then b else a)

def Scheme.result (s : ℕ) := P.run s (P.ask 0)

lemma Scheme.retain {R : ℝ}
    (ok : ∀ q : ℝ, 0 ≤ q → q ≤ R → q ≤ P.ratio (P.ask q)) (s : ℕ) (a : A)
    (ha : 0 ≤ P.ratio a) (hb : R ≤ factor s * P.ratio a) :
    0 ≤ P.ratio (P.run s a) ∧ 128 / 129 * R ≤ P.ratio (P.run s a) := by
  induction s generalizing a with
  | zero =>
    norm_num [factor] at hb
    exact ⟨ha, by rw [Scheme.run]; linarith⟩
  | succ s ih =>
    have hh : 0 ≤ factor s := zero_le_one.trans (factor_ge _)
    have hq := mul_nonneg hh ha
    rw [factor_succ, mul_assoc] at hb
    rw [Scheme.run]
    dsimp only
    split
    · rename_i h
      exact ih _ (hq.trans h) (hb.trans (mul_le_mul_of_nonneg_left h hh))
    · rename_i h
      exact ih a ha (le_of_not_gt fun he => h (ok _ hq he.le))

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.Scheme.denom
#print axioms QuantumLearning.WordSelection.Scheme.test
#print axioms QuantumLearning.WordSelection.factor_ge
#print axioms QuantumLearning.WordSelection.factor_succ
#print axioms QuantumLearning.WordSelection.Scheme.retain

