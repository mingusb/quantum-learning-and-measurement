import LearnBridgePeriodicWindow
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Hilbert-valued coefficients of a finite orthogonal system
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Y ι : Type*} [MeasurableSpace Y] {μ : Measure Y}
  {c : ℝ} {φ : ι → Y → ℂ} {f : Y → E}

namespace Bessel

def coeff (μ : Measure Y) (φ : Y → ℂ) (f : Y → E) := ∫ y, conj (φ y) • f y ∂μ

def synth (s : Finset ι) (φ : ι → Y → ℂ) (v : ι → E) (y : Y) :=
  ∑ i ∈ s, φ i y • v i

structure System (μ : Measure Y) (φ : ι → Y → ℂ) (c : ℝ) : Prop where
  positive : 0 < c
  measurable : ∀ i, AEStronglyMeasurable (φ i) μ
  small : ∀ i y, ‖φ i y‖ ≤ 1
  diag : ∀ i, (∫ y, conj (φ i y) * φ i y ∂μ) = (c:ℂ)
  off : ∀ i j, i ≠ j → (∫ y, conj (φ i y) * φ j y ∂μ) = 0

variable (S : System μ φ c) (s : Finset ι) (v : ι → E)
include S

omit [CompleteSpace E] in
theorem System.product (hf : Integrable f μ) (i : ι) :
    Integrable (fun y => conj (φ i y) • f y) μ :=
  hf.bdd_smul (φ := fun y => conj (φ i y)) 1
    ((show Continuous (starRingEnd ℂ) from Complex.continuous_conj).comp_aestronglyMeasurable (S.measurable i))
    (Eventually.of_forall fun y => (RCLike.norm_conj _).le.trans (S.small i y))

variable [IsFiniteMeasure μ]

omit [CompleteSpace E] in
theorem System.scaled (i : ι) (x : E) : Integrable (fun y => φ i y • x) μ :=
  (integrable_const x).bdd_smul 1 (S.measurable i) (Eventually.of_forall (S.small i))

omit [CompleteSpace E] in
theorem System.synth_int : Integrable (synth s φ v) μ :=
  integrable_finsetSum _ fun i _ => S.scaled i (v i)

theorem System.coeff_synth {i : ι} (hi : i ∈ s) :
    coeff μ (φ i) (synth s φ v) = (c:ℂ) • v i := by
  simp only [coeff,synth,smul_sum]
  rw [integral_finsetSum _ (fun j _ => S.product (S.scaled j (v j)) i)]
  simp_rw [smul_smul,integral_smul_const]
  rw [sum_eq_single_of_mem i hi,S.diag]
  intro j _ hj
  rw [S.off i j hj.symm,zero_smul]

#print axioms System.coeff_synth

end Bessel
end QuantumLearning.Stationary
