import LearnBridgeDarkRead

/-!
# All integer moments, allowing different weights for the even and odd signals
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

def factorialBound (j : ℕ) := 2 * Real.exp 2 * j.factorial

theorem factorialBound_pos (j : ℕ) : 0 < factorialBound j := by
  unfold factorialBound
  positivity

theorem power_le_exp (j : ℕ) (hx : 0 ≤ x) (ht : 0 < t) :
    x^j ≤ Real.exp (x/t) * (j.factorial * t^j) := by
  have h := Real.pow_div_factorial_le_exp (x/t) (div_nonneg hx ht.le) j
  rw [div_pow,div_div] at h
  rw [mul_comm (j.factorial:ℝ)]
  exact (div_le_iff₀ (by positivity)).mp h

theorem moment_of_exp (j : ℕ) (hf : ∀ i, 0 ≤ f i) (ht : 0 < t)
    (h : L.avg (fun i => Real.exp (f i/t)) ≤ 2 * Real.exp 2) :
    L.avg (fun i => f i ^ j) ≤ factorialBound j * t^j := by
  refine le_trans (Law.mono _ fun i => power_le_exp j (hf i) ht) ?_
  rw [Law.right,factorialBound,mul_assoc (2 * _)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem reading_moment (j : ℕ) (hk : 0 < k) (ht : 0 < t) (hw : 0 ≤ w)
    (h₀ : w ≤ k * B.κ * t) (h₁ : w^2 * (B.ρ+p.val) ≤ k * B.κ * t^2) :
    (shots B p k).avg (fun z => (w * |reading B z - p.val|)^j) ≤
      factorialBound j * t^j := by
  refine moment_of_exp j (fun z => mul_nonneg hw (abs_nonneg _)) ht ?_
  have hκ := B.contrast
  let y := w/(k*B.κ*t)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : |y| ≤ 1 := by rw [abs_of_nonneg hy]; exact (div_le_one (by positivity)).mpr h₀
  have he := Real.abs_exp_sub_one_le hy'
  rw [abs_of_nonneg hy] at he
  have hf := (le_abs_self _).trans he
  have h (z : Outcomes k) :
      w * |reading B z - p.val|/t = k*B.κ*y*|reading B z - p.val| := by
    unfold y
    field_simp
  simp_rw [h]
  refine (reading_mgf B p hy k).trans ?_
  gcongr
  have hρ := B.rho_nonneg
  have hp := p.property.1
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf (add_nonneg hρ hp)) (by positivity : 0 ≤ k*B.κ*y)) ?_
  unfold y
  field_simp
  linarith

#print axioms reading_moment

end Dark
end QuantumLearning.Stationary
