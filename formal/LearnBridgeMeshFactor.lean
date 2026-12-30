import LearnBridgeModeFit
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-!
# Positive matrix masses as finite Gram factors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum
open scoped Classical
variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

open scoped ComplexOrder MatrixOrder

theorem factorize (H : Matrix ι ι ℂ) (hc : H.PosSemidef) :
    ∃ U : ι → Fiber ι, ∀ i j, inner ℂ (U i) (U j) = H i j := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun k => B k i),fun i j => ?_⟩
  rw [hB,Matrix.star_eq_conjTranspose,Matrix.mul_apply,EuclideanSpace.inner_eq_star_dotProduct]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem compress {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (W : ι → E) :
    ∃ U : ι → Fiber ι, ∀ i j, inner ℂ (U i) (U j) = inner ℂ (W i) (W j) :=
  factorize _ (Matrix.posSemidef_gram ℂ W)

def energy (U : ι → Fiber ι) := ∑ i, ‖U i‖^2

theorem energy_nn (U : ι → Fiber ι) : 0 ≤ energy U := sum_nonneg fun _ _ => sq_nonneg _

theorem block (P : Spectrum ι M) (D : Set ℝ) :
    ∃ U : ι → Fiber ι, energy U = P.ν.real D ∧
      ∀ i j, inner ℂ (U i) (U j) = ∫ w in D, P.entry i j w ∂P.ν := by
  let ν := P.ν.restrict D
  have hr : ν ≤ P.ν := Measure.restrict_le_self
  have hmem (i : ι) : MemLp (P.vector i) 2 ν :=
    MemLp.of_bound (P.strong i).aestronglyMeasurable 1
      (ae_mono hr (P.vector_le i))
  let W (i : ι) := (hmem i).toLp _
  obtain ⟨U,hu⟩ := compress W
  have hi (i j : ι) : inner ℂ (U i) (U j) = ∫ w in D, P.entry i j w ∂P.ν := by
    rw [hu,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem i).coeFn_toLp,(hmem j).coeFn_toLp] with w h₁ h₂
    rw [show W i w = P.vector i w from h₁,show W j w = P.vector j w from h₂]
    rfl
  refine ⟨U,?_,hi⟩
  have he (i : ι) : ‖U i‖^2 = (∫ w in D, P.entry i i w ∂P.ν).re := by
    rw [← hi,← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  simp only [energy,he,← Complex.re_sum]
  rw [← integral_finsetSum _ fun i _ => (P.entry_int i i).integrableOn]
  have ho : (∫ w in D, ∑ i, P.entry i i w ∂P.ν) = ∫ _ in D, (1:ℂ) ∂P.ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mono hr P.normalized] with w hw
    simpa [entry,inner_self_eq_norm_sq_to_K] using congrArg Complex.ofReal hw
  rw [ho,setIntegral_const]
  simp

#print axioms factorize
#print axioms block

end Mesh
end Bands
end QuantumLearning.Stationary
