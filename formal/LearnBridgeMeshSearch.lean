import LearnBridgeMeshFactor

/-!
# Every continuous criterion has a positive least-cost fit on a fixed mesh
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

abbrev Grid (A : Finset ℝ) (ι : Type) [Fintype ι] := A → ι → Fiber ι

def burden (s : ℝ) (X : Grid A ι) :=
  ∑ a : A, profile s a.val * energy (X a)

def feasible (A : Finset ℝ) (ι : Type) [Fintype ι] (M s : ℝ) :=
  {X : Grid A ι | burden s X ≤ M}

def coefficient (X : Grid A ι) (i j : ι) (n : ℤ) :=
  ∑ a : A, (weight n a.val:ℂ) * inner ℂ (X a i) (X a j)

def covariance (X : Grid A ι) (i j : ι) (t : ℝ) :=
  ∑ a : A, wave (-a.val) t * inner ℂ (X a i) (X a j)

theorem continuous_burden (A : Finset ℝ) (ι : Type) [Fintype ι] (s : ℝ) :
    Continuous (burden (A := A) (ι := ι) s) := by
  unfold burden energy
  fun_prop

theorem continuous_coefficient (A : Finset ℝ) (i j : ι) (n : ℤ) :
    Continuous (fun X : Grid A ι => coefficient X i j n) := by
  unfold coefficient
  fun_prop

theorem energy_le (X : Grid A ι) (s : ℝ) :
    ∑ a, energy (X a) ≤ burden s X :=
  sum_le_sum fun a _ => le_mul_of_one_le_left (energy_nn _) (profile_one s a.val)

theorem radius {X : Grid A ι} (hx : X ∈ feasible A ι M s) : ‖X‖ ≤ √M := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  have he : ‖X a i‖^2 ≤ energy (X a) :=
    single_le_sum (f := fun k => ‖X a k‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact Real.le_sqrt_of_sq_le (he.trans
    ((single_le_sum (f := fun b => energy (X b)) (fun _ _ => energy_nn _) (mem_univ a)).trans
      ((energy_le X s).trans hx)))

theorem compact (A : Finset ℝ) (ι : Type) [Fintype ι] (M s : ℝ) :
    IsCompact (feasible A ι M s) :=
  (isCompact_closedBall 0 (√M)).of_isClosed_subset
    (isClosed_le (continuous_burden A ι s) continuous_const)
      (fun _ hx => by simpa only [Metric.mem_closedBall,dist_zero_right] using radius hx)

theorem minimize (hm : 0 ≤ M) (s : ℝ) {f : Grid A ι → ℝ} (hf : Continuous f) :
    ∃ X ∈ feasible A ι M s, ∀ Y ∈ feasible A ι M s, f X ≤ f Y := by
  have hz : (0 : Grid A ι) ∈ feasible A ι M s := by
    simpa [feasible,burden,energy] using hm
  obtain ⟨X,hX,h⟩ := (compact A ι M s).exists_isMinOn ⟨0,hz⟩ hf.continuousOn
  exact ⟨X,hX,fun _ hY => h hY⟩

#print axioms continuous_coefficient
#print axioms minimize

end Mesh
end Bands
end QuantumLearning.Stationary
