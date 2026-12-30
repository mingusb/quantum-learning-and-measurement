import WordSelectionScheduleBound

/-!
# The number of scheduling queries, including the initial call
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {A : Type*}

def rounds (m : ℕ) : ℕ := Nat.clog 2 (128 * Nat.clog 2 (1 + 6 * m))

lemma rounds_enough (m : ℕ) : 1 + 6 * (m:ℝ) ≤ factor (rounds m) := by
  let k := Nat.clog 2 (1 + 6*m)
  have h : 1 + 6 * (m:ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast Nat.le_pow_clog (b:=2) (by decide) (1 + 6*m)
  have hg : (2:ℝ) ≤ (129 / 128:ℝ)^128 := by
    have hb := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1 / 128) 128
    norm_num at hb ⊢
  refine h.trans ((pow_le_pow_left₀ (by norm_num) hg k).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 129 / 128)
    (Nat.le_pow_clog (by decide) _)

inductive Calls (P : Scheme A) : ℕ → A → List ℝ → A → Prop where
  | done (a : A) : Calls P 0 a [] a
  | step (s : ℕ) (a : A) (qs : List ℝ) (c : A) (q : ℝ) (b : A)
      (level : q = factor s * P.ratio a) (answer : b = P.ask q)
      (next : Calls P s (if q ≤ P.ratio b then b else a) qs c) :
      Calls P (s+1) a (q :: qs) c

theorem Scheme.calls (P : Scheme A) (s : ℕ) (a : A) :
    ∃ qs, Calls P s a qs (P.run s a) ∧ qs.length = s := by
  induction s generalizing a with
  | zero => exact ⟨[], .done _, rfl⟩
  | succ s ih =>
    let q := factor s * P.ratio a
    obtain ⟨qs,h,hq⟩ := ih (if q ≤ P.ratio (P.ask q) then P.ask q else a)
    exact ⟨q :: qs, .step _ _ _ _ q (P.ask q) rfl rfl h, by simp [hq]⟩

theorem Scheme.total (P : Scheme A) (m : ℕ) :
    ∃ qs, Calls P (rounds m) (P.ask 0) qs (P.result (rounds m)) ∧
      (0 :: qs).length = rounds m + 1 := by
  obtain ⟨qs,h,hq⟩ := P.calls (rounds m) (P.ask 0)
  exact ⟨qs,h,by simp [hq]⟩

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.rounds_enough
#print axioms QuantumLearning.WordSelection.Scheme.calls
#print axioms QuantumLearning.WordSelection.Scheme.total

