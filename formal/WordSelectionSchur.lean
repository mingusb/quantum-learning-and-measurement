import WordSelectionBlock

/-!
# The two signs give linear matrix inequalities for a device price
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordContour WordArms
variable {n : Type} [Fintype n] [DecidableEq n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}
    {r b K : ℝ}

theorem charge_iff (hr : 0 < r) (hf : tester S X)
    (hv : proc S (V*Vᴴ)) (hd : rp X (W*Vᴴ+V*Wᴴ) = 0) :
    charge V W r X ≤ K ↔
    ampSq X (V+(r * Complex.I) • W) ≤ 1 + K ∧
    ampSq X (V+((-r:ℝ) * Complex.I) • W) ≤ 1 + K := by
  rw [amplitude_expansion hf hv hd, amplitude_expansion hf hv hd]
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_zero, add_zero,
    neg_sq]
  rw [WordArms.charge]
  rcases le_total 0 (tag V W X) with h|h
  · rw [abs_of_nonneg h]
    constructor
    · intro hh
      constructor <;> linarith only [hh, mul_nonneg hr.le h]
    · rintro ⟨ha,_⟩
      linarith only [ha]
  rw [abs_of_nonpos h]
  constructor
  · intro hh
    constructor <;> linarith only [hh,mul_nonpos_of_nonneg_of_nonpos hr.le h]
  · rintro ⟨_,ha⟩
    linarith only [ha]

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.charge_iff

