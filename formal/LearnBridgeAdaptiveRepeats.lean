import LearnBridgePilotCount

/-!
# Integer allocation with a pilot lower-tail envelope
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Samples
open Calibration ProductTest
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k m : ℕ}

variable {A c q : ℝ}

def repeats (A : ℝ) (w : Outcomes k) := k + ⌈A * count w⌉₊

theorem repeats_ge (A : ℝ) (w : Outcomes k) : k ≤ repeats A w :=
  Nat.le_add_right _ _

theorem repeats_pos (hk : 0 < k) (A : ℝ) (w : Outcomes k) : 0 < repeats A w :=
  hk.trans_le (repeats_ge _ _)

theorem repeats_lower (A : ℝ) (w : Outcomes k) :
    k + A * count w ≤ (repeats A w : ℝ) := by
  rw [repeats,Nat.cast_add]
  exact add_le_add le_rfl (Nat.le_ceil _)

theorem repeats_upper (hA : 0 ≤ A) (w : Outcomes k) :
    (repeats A w : ℝ) ≤ k + A * count w + 1 := by
  rw [repeats,Nat.cast_add,add_assoc]
  exact add_le_add le_rfl (Nat.ceil_lt_add_one (mul_nonneg hA (count_nonneg _))).le

theorem repeats_mean (p : Set.Icc (0:ℝ) 1) (hA : 0 ≤ A) (hk : 0 < k) :
    (iid (coin p) k).avg (fun w => (repeats A w : ℝ)) ≤ k * (2 + A * p.val) := by
  refine ((iid (coin p) k).mono (repeats_upper hA)).trans ?_
  rw [Law.add,Law.add,Law.const,Law.left,count_mean,Law.const]
  have hc : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem inverse_point (hk : 0 < k) (hA : 0 ≤ A) (p : Set.Icc (0:ℝ) 1)
    (w : Outcomes k) :
    1/(repeats A w : ℝ)^2 ≤
      (1/(k:ℝ)^2) * (1/(1+A*p.val/4)^2 + envelope p w) := by
  have hp := p.property.1
  rcases le_total (count w) (k*p.val/4) with hh | hh
  · refine (one_div_le_one_div_of_le (by positivity : (0:ℝ) < k^2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (repeats_ge A w)) 2)).trans ?_
    exact le_mul_of_one_le_right (by positivity)
      ((envelope_low w hh).trans (le_add_of_nonneg_left (by positivity)))
  have h : k * (1+A*p.val/4) ≤ (repeats A w : ℝ) :=
    le_trans (by linarith [mul_le_mul_of_nonneg_left hh hA]) (repeats_lower A w)
  rw [mul_add]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) (envelope_pos _ _).le))
  rw [div_mul_div_comm,one_mul,← mul_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h _)

theorem inverse_mean (hk : 0 < k) (hA : 0 ≤ A) (p : Set.Icc (0:ℝ) 1) :
    (iid (coin p) k).avg (fun w => 1/(repeats A w : ℝ)^2) ≤
      (1/(k:ℝ)^2) * (1/(1+A*p.val/4)^2 + Real.exp (-(k:ℝ)*p.val/4)) := by
  refine ((iid (coin p) k).mono (inverse_point hk hA p)).trans ?_
  rw [Law.left,Law.add,Law.const]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (envelope_mean p k)) (by positivity)

#print axioms repeats_mean
#print axioms inverse_point
#print axioms inverse_mean

end Samples
end QuantumLearning.Stationary
