import LearnBridgePlanMinimum

/-!
# Power loss after minimizing over the common mesh
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

namespace Book
variable (R : Book ι M G)

theorem score_nn (P : Spectrum ι M) (p : ℕ) (w : R.Record) : 0 ≤ R.score P p w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pow_nonneg (Gate.gap_nn _ _) _

theorem compare (P Q : Spectrum ι M) (p : ℕ) (w : R.Record) :
    R.score Q p w ≤ 2^p * (R.score P p w + measured P Q p R.J) := by
  unfold score residual measured Project.last
  simp only [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    power_pair (Gate.gap_nn _ _) (Gate.gap_nn _ _) (Gate.gap_nn _ _) (Gate.triangle _ _ _) p

theorem sandwich (P Q : Spectrum ι M) (p : ℕ) (w : R.Record) :
    measured P Q p R.J ≤ 2^p * (R.score P p w + R.score Q p w) := by
  unfold score residual measured Project.last
  simp only [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun l _ => sum_le_sum fun a _ => ?_
  have he := Gate.triangle (target P a.val) (R.guess (w l) a) (target Q a.val)
  rw [Gate.gap_comm (target P _) (R.guess (w l) a)] at he
  exact power_pair (Gate.gap_nn _ _) (Gate.gap_nn _ _) (Gate.gap_nn _ _) he p

def deviation (ι : Type) [Fintype ι] (C : ℝ) (j : ℕ) :=
  2^(2*j) * (C + 2^(2*j) * (C + density ι j))

theorem deviation_nn (ι : Type) [Fintype ι] (hc : 0 ≤ C) (j : ℕ) :
    0 ≤ deviation ι C j := by
  have := density_nn ι j
  unfold deviation
  positivity

theorem measured_fit (hm : 0 ≤ M) (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : 1 ≤ j) {w : R.Record} (he : R.score P (2*j) w ≤ C * R.δ^(2*j)) :
    measured P (R.solution hm (2*j) w).val (2*j) R.J ≤ deviation ι C j * R.δ^(2*j) := by
  obtain ⟨X,hx,_,hh⟩ := Mesh.approximate hp hd.positive hd.accuracy
  have hu := R.minimal hm (2*j) w hx
  have hv := R.compare P (Mesh.realization hx).val (2*j) w
  have hl := measured_power (hh 2 le_rfl) R.J hj
  have hz := hu.trans (hv.trans (mul_le_mul_of_nonneg_left (add_le_add he hl) (by positivity)))
  refine (R.sandwich _ _ _ w).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add he hz)
    (by positivity : 0 ≤ (2:ℝ)^(2*j))).trans_eq (by unfold deviation; ring)

#print axioms measured_fit

end Book

end Plan
end Dark
end QuantumLearning.Stationary
