import WordSelectionBinaryNetwork
import PaperAuditFifthNetwork
import WordSelectionMillion

/-! # A scale search for an approximate scheduler

A query supplies a weighted list. The approximation factor multiplies
the fixed term of the cost, not the measured loss on the selected list.
All updates use only the witnessed ratio.
-/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Phase WordBinary WordFamily WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable {A : Type*} (P : Scheme A) (α : ℝ)

def worth (a : A) := P.x a / (α + P.cost a)
def magnify (s : ℕ) := (1025 / 1024 : ℝ)^(2^s)

lemma mag_one (s : ℕ) : 1 ≤ magnify s :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1025 / 1024)

lemma mag_step (s : ℕ) : magnify (s+1) = magnify s * magnify s := by
  rw [magnify,magnify,pow_succ,pow_mul,sq]

lemma mag_sufficient (k : ℕ) : WordSelection.factor k ≤ magnify (k+3) := by
  rw [WordSelection.factor,magnify,pow_add, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma denom (hα : 0 < α) (a : A) : 0 < α + P.cost a :=
  add_pos_of_pos_of_nonneg hα (P.nonneg a)

lemma worth_test (hα : 0 < α) (q : ℝ) (a : A) :
    q ≤ worth P α a ↔ α*q ≤ P.x a - q*P.cost a := by
  rw [worth,le_div_iff₀ (denom P α hα a)]
  constructor <;> intro <;> linarith

def refineAt : ℕ → A → A
  | 0, a => a
  | k+1, a =>
    let q := magnify k * worth P α a
    let b := P.ask q
    refineAt k (if q ≤ worth P α b then b else a)

def selectAt (k : ℕ) := refineAt P α k (P.ask 0)

lemma bisect {R : ℝ}
    (ok : ∀ q : ℝ, 0 ≤ q → q ≤ R → q ≤ worth P α (P.ask q))
    (s : ℕ) (a : A) (ha : 0 ≤ worth P α a)
    (hb : R ≤ magnify s * worth P α a) :
    0 ≤ worth P α (refineAt P α s a) ∧
      1024/1025 * R ≤ worth P α (refineAt P α s a) := by
  induction s generalizing a with
  | zero =>
    norm_num [magnify] at hb
    exact ⟨ha, by rw [refineAt]; linarith⟩
  | succ s ih =>
    have h := zero_le_one.trans (mag_one s)
    have hq := mul_nonneg h ha
    rw [mag_step,mul_assoc] at hb
    rw [refineAt]
    dsimp only
    split
    · rename_i hh
      exact ih _ (hq.trans hh) (hb.trans (mul_le_mul_of_nonneg_left hh h))
    · rename_i hh
      exact ih _ ha (le_of_not_gt fun he => hh (ok _ hq he.le))

end QuantumLearning.FifthSearch

#print axioms QuantumLearning.FifthSearch.mag_step
#print axioms QuantumLearning.FifthSearch.mag_sufficient
#print axioms QuantumLearning.FifthSearch.worth_test
#print axioms QuantumLearning.FifthSearch.bisect
