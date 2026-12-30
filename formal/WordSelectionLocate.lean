import WordSelectionSteps

/-!
# Selection by threshold tests without a known approximation ratio
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {Ω : Type} {R : ℝ} {value : Ω → ℝ} {ask : Query Ω}

def Answers (R : ℝ) (value : Ω → ℝ) (ask : Query Ω) :=
  ∀ q, 0 < q → match ask q with
    | none => R ≤ q
    | some w => q ≤ value w

def Bracketed (R : ℝ) (value : Ω → ℝ) (s : ℕ) (v : ℝ × Ω) :=
  0 ≤ v.1 ∧ v.1 ≤ value v.2 ∧ R ≤ stretch s * v.1

theorem refineWord_ok (h : Answers R value ask) (s : ℕ) (v : ℝ × Ω)
    (hv : Bracketed R value (s+1) v) (h₀ : ask 0 = none) :
    Bracketed R value s (refineWord ask s v) := by
  obtain ⟨ha,hb,hc⟩ := hv
  rw [stretch_succ, mul_assoc] at hc
  by_cases hz : v.1 = 0
  · simpa [refineWord,hz,h₀,Bracketed] using
      (show 0 ≤ value v.2 ∧ R ≤ 0 by simpa [hz] using And.intro hb hc)
  have hp := mul_pos (zero_lt_one.trans_le (stretch_one s)) (lt_of_le_of_ne ha (Ne.symm hz))
  have hh := h _ hp
  unfold refineWord
  dsimp only
  split <;> rename_i he <;> rw [he] at hh
  · exact ⟨ha,hb,hh⟩
  exact ⟨hp.le,hh,hc⟩

theorem choose_word (h : Answers R value ask) (h₀ : ask 0 = none)
    (s : ℕ) (v : ℝ × Ω) (hv : Bracketed R value s v) :
    R ≤ 513 / 512 * value (search ask s v).2 := by
  induction s generalizing v with
  | zero =>
    have ha := hv.2.2
    norm_num [stretch] at ha
    rw [search]
    linarith only [ha,hv.2.1]
  | succ s ih =>
    exact ih _ (refineWord_ok h s v hv h₀)

theorem choose_scale {α J : ℝ} {m : ℕ}
    (h : Answers (α^2*J/(499/50)) value ask) (h₀ : ask 0 = none)
    (v : ℝ × Ω) (hv : 0 ≤ v.1 ∧ v.1 ≤ value v.2 ∧
      α^2*J/(499/50) ≤ (2+6*m)*v.1) (hn : ∀ w, 0 ≤ value w) :
    α^2 * J / 10 ≤ value (search ask (steps m) v).2 := by
  have hh := choose_word h h₀ (steps m) v ⟨hv.1, hv.2.1,
    hv.2.2.trans (mul_le_mul_of_nonneg_right (stretch_steps m) hv.1)⟩
  linarith only [hh, hn (search ask (steps m) v).2]

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.refineWord_ok
#print axioms QuantumLearning.WordSelection.choose_word
#print axioms QuantumLearning.WordSelection.choose_scale

