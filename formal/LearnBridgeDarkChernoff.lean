import LearnBridgeDarkMoment

/-!
# Exponent for a rescaled, clipped frequency
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_pos (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num

theorem mark_le (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> norm_num

theorem mark_yes {P : Prop} (h : P) : mark P = 1 := ite_eq_left h
theorem mark_no {P : Prop} (h : ¬P) : mark P = 0 := ite_eq_right h

theorem mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · rw [mark_yes hp,mark_yes (h hp)]
  rw [mark_no hp]
  exact mark_pos _

theorem mark_union {P : Prop} {Q : I → Prop} (h : P → ∃ i, Q i) :
    mark P ≤ ∑ i : I, mark (Q i) := by
  by_cases hp : P
  · obtain ⟨i,hi⟩ := h hp
    refine (mark_mono (fun _ => hi)).trans (single_le_sum (f := fun j => mark (Q j))
      (fun j _ => mark_pos _) (mem_univ i))
  rw [mark_no hp]
  exact sum_nonneg fun _ _ => mark_pos _

theorem mark_exp (x : ℝ) (hy : 0 ≤ y) (z : ℝ) :
    mark (x < z) ≤ Real.exp (-(y*x)) * Real.exp (y*z) := by
  by_cases hz : x < z
  · rw [mark_yes hz,← Real.exp_add,Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left hz.le hy]
  rw [mark_no hz]
  positivity

theorem reading_tail (k : ℕ) (hx : 0 ≤ x) (h : (B.ρ+p.val)*(Real.exp x - 1) ≤ a) :
    (shots B p k).avg (fun z => mark (2*a < |reading B z - p.val|)) ≤
      2 * Real.exp (-(k * B.κ * x * a)) := by
  have hκ := B.contrast
  have hy : 0 ≤ k * B.κ * x := by positivity
  refine le_trans (Law.mono _ fun z => mark_exp (2*a) hy |reading B z - p.val|) ?_
  rw [Law.left]
  refine (mul_le_mul_of_nonneg_left (reading_mgf B p hx k) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  gcongr
  linarith [mul_le_mul_of_nonneg_left h hy]

theorem scaled_tail (k : ℕ) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (h : w*(B.ρ+p.val)*(Real.exp x - 1) ≤ a)
    (hd : d*w ≤ k * B.κ * x * a) (ha : 0 ≤ a) :
    (shots B p k).avg (fun z => mark (2*a < w*|reading B z - p.val|)) ≤
      2 * Real.exp (-d) := by
  rcases hw.eq_or_lt with hw | hw
  · simp_rw [← hw,zero_mul,mark_no (not_lt_of_ge (by positivity : 0 ≤ 2*a)),Law.const]
    positivity
  have he (z : Outcomes k) : 2*a < w*|reading B z - p.val| ↔
      2*(a/w) < |reading B z - p.val| := by rw [← mul_div_assoc,div_lt_iff₀' hw]
  simp_rw [he]
  refine (reading_tail k hx ((le_div_iff₀' hw).mpr (by rwa [← mul_assoc]))).trans ?_
  rw [← mul_div_assoc]
  gcongr
  exact (le_div_iff₀ hw).mpr hd

#print axioms reading_tail
#print axioms scaled_tail

end Dark
end QuantumLearning.Stationary
