import WordSelectionFirst

/-!
# Initial scale from one additive scheduling call
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordFamily WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)

variable (O : Scheduler slots α)

def initialWord (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) : Ω := O.pick (weights S X D)

def initial (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) : ℝ :=
  ∑ i ∈ slots (initialWord O S X D), weights S X D i

include hv hx hV hD in
theorem first_bound (hm : ∀ w, (slots w).card ≤ m) (w : Ω) :
    α * score S X D (slots w) ≤ (1 + 2*m) * initial O S X D := by
  have ha := O.works (weights S X D) (weights_nonneg hv hV hD) w
  change _ ≤ initial O S X D at ha
  have hp : 0 ≤ initial O S X D :=
    Finset.sum_nonneg fun i _ => weights_nonneg hv hV hD i
  rw [WordFamily.score, mul_max_of_nonneg _ _ O.range.1]
  apply max_le
  · exact ha.trans (le_mul_of_one_le_left hp (by simp))
  · refine (mul_le_mul_of_nonneg_left (phase_warm hv hx hV hD (slots w)) O.range.1).trans ?_
    rw [show ∀ a b : ℝ, α * (a * (2 * b)) = 2 * a * (α * b) by intros; ring]
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith [show ((slots w).card:ℝ) ≤ m by exact_mod_cast hm w]) hp)

variable [Fintype Ω] [Nonempty Ω]

include hv hx hV hD in
theorem warm (hm : ∀ w, (slots w).card ≤ m) {J : ℝ}
    (hJ : J ≤ 10 * benchmark slots S X D) :
    0 ≤ initial O S X D ∧ initial O S X D ≤ score S X D (slots (initialWord O S X D)) ∧
    α^2 * J / (499/50) ≤ (2 + 6*m) * initial O S X D := by
  have hi : 0 ≤ initial O S X D :=
    Finset.sum_nonneg fun i _ => weights_nonneg hv hV hD i
  refine ⟨hi, le_max_left _ _, ?_⟩
  obtain ⟨w,hw⟩ := winning_word slots S X D
  rw [hw] at hJ
  have h := first_bound hv hx hV hD O hm w
  have h₂ : α^2 ≤ α := by nlinarith [O.range.1,O.range.2]
  have hb := mul_le_mul_of_nonneg_right h₂ (score_nonneg S X D (slots w))
  linarith only [hi, mul_nonneg (Nat.cast_nonneg m) hi, hb, h,
    mul_le_mul_of_nonneg_left hJ (sq_nonneg α)]

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.first_bound
#print axioms QuantumLearning.WordSelection.warm

