import LearnBridgeOrderedDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positive spectra in the trace reference measure
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

abbrev Fiber (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι

structure Spectrum (ι : Type) [Fintype ι] (M : ℝ) where
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  mass : ν.real Set.univ ≤ M
  vector : ι → ℝ → Fiber ι
  strong : ∀ i, StronglyMeasurable (vector i)
  normalized : ∀ᵐ w ∂ν, ∑ i, ‖vector i w‖^2 = 1

attribute [instance] Spectrum.finite

namespace Spectrum

variable (P : Spectrum ι M)

include P in
theorem nonneg : 0 ≤ M := measureReal_nonneg.trans P.mass

theorem vector_le (i : ι) : ∀ᵐ w ∂P.ν, ‖P.vector i w‖ ≤ 1 := by
  filter_upwards [P.normalized] with w hw
  have hh := (single_le_sum (f := fun i => ‖P.vector i w‖^2)
    (fun i _ => sq_nonneg _) (mem_univ i)).trans_eq hw
  nlinarith

def entry (i j : ι) (w : ℝ) := inner ℂ (P.vector i w) (P.vector j w)

theorem entry_strong (i j : ι) : StronglyMeasurable (P.entry i j) :=
  (P.strong i).inner (P.strong j)

theorem entry_le (i j : ι) : ∀ᵐ w ∂P.ν, ‖P.entry i j w‖ ≤ 1 := by
  filter_upwards [P.vector_le i,P.vector_le j] with w hi hj
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hi).trans hj)

theorem entry_int (i j : ι) : Integrable (P.entry i j) P.ν :=
  (integrable_const _).mono' (P.entry_strong i j).aestronglyMeasurable (P.entry_le i j)

def kernel (i j : ι) (t : ℝ) := ∫ w, wave (-w) t * P.entry i j w ∂P.ν

theorem kernel_continuous (i j : ι) : Continuous (P.kernel i j) := by
  unfold kernel
  refine continuous_of_dominated (bound := fun w => ‖P.entry i j w‖)
    (fun t => ?_) (fun t => ?_) (P.entry_int i j).norm
    (Eventually.of_forall fun w => ((wave_continuous (-w)).mul continuous_const))
  · exact ((show Continuous (fun w => wave (-w) t) by unfold wave; fun_prop).stronglyMeasurable.mul
      (P.entry_strong i j)).aestronglyMeasurable
  exact Eventually.of_forall fun w => by rw [norm_mul,wave_norm,one_mul]

theorem kernel_bound (i j : ι) (t : ℝ) : ‖P.kernel i j t‖ ≤ M := by
  refine (norm_integral_le_of_norm_le (f := fun w => wave (-w) t * P.entry i j w)
    (integrable_const (1:ℝ) (μ := P.ν)) ?_).trans ?_
  · filter_upwards [P.entry_le i j] with w hw
    rw [norm_mul,wave_norm,one_mul]
    exact hw
  simpa only [integral_const,smul_eq_mul,mul_one] using P.mass

#print axioms vector_le
#print axioms kernel_continuous
#print axioms kernel_bound

end Spectrum
end QuantumLearning.Stationary
