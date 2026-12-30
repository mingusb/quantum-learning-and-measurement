import LearnBridgeProjAxis

/-!
# Euclidean error envelopes after centering, coordinate projection and scalar weighting
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

def centered (L : Law X) (f : X → ℝ) (x : X) := f x - L.avg f

theorem centered_zero (L : Law X) (f : X → ℝ) : L.avg (centered L f) = 0 := by
  unfold centered
  rw [Law.sub,Law.const,sub_self]

theorem centered_error (L : Law X) (f : X → ℝ) (x : ℝ) (p : ℕ) :
    L.avg (fun y => |centered L f y|^p) ≤
      (2^p * 2) * L.avg (fun y => |f y-x|^p) := by
  have hl := L.avg_abs (fun y => f y-x)
  rw [Law.sub,Law.const] at hl
  have ht := (pow_le_pow_left₀ (abs_nonneg _) hl p).trans
    (average_power L _ (fun y => abs_nonneg _) _)
  have he (y : X) : |centered L f y| ≤ |f y - x| + |L.avg f - x| := by
    rw [centered,← sub_sub_sub_cancel_right (f y) (L.avg f) x]
    exact abs_sub _ _
  refine (L.mono fun y => power_pair (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (he y) p).trans ?_
  rw [Law.left,Law.add,Law.const,mul_assoc,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (by positivity)

def fluctuation (L : Law X) (F : X → Feature ι) (a : Axis ι) (r : ℝ) (x : X) :=
  r * axis a (F x - Original.mean L F)

omit [Fintype ι] in
theorem fluctuation_zero (L : Law X) (F : X → Feature ι) (a : Axis ι) (r : ℝ) :
    L.avg (fluctuation L F a r) = 0 := by
  unfold fluctuation
  simp only [map_sub,axis_mean,Law.left,Law.sub,Law.const,sub_self,mul_zero]

theorem fluctuation_bound (L : Law X) (F : X → Feature ι) (a : Axis ι) (r : ℝ)
    (U : Feature ι) (j : ℕ) :
    Samples.moment L (fluctuation L F a r) (2*j) ≤
      (r^2)^j * ((2^(2*j) * 2) * L.avg (fun y => Original.size (F y-U)^(2*j))) := by
  let f (x : X) := axis a (F x)
  have h (y : X) :
      fluctuation L F a r y ^ (2*j) = (r^2)^j * |centered L f y|^(2*j) := by
    rw [fluctuation,map_sub,axis_mean,mul_pow,← pow_mul,(even_two_mul j).pow_abs]
    rfl
  simp only [Samples.moment,h,Law.left]
  refine mul_le_mul_of_nonneg_left ((centered_error L f (axis a U) (2*j)).trans
    (mul_le_mul_of_nonneg_left (L.mono fun y => ?_) (by positivity))) (by positivity)
  have hx := axis_le a (F y-U)
  rw [map_sub] at hx
  exact pow_le_pow_left₀ (abs_nonneg _) hx _

#print axioms fluctuation_bound

end Project
end Dark
end QuantumLearning.Stationary
