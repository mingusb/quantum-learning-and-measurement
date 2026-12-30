import LearnBridgeLineDerivative

/-!
# Joint derivative energy over different line amplitudes
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

namespace Setting
variable (D : Setting H G) (g : Seed)

variable [FiniteDimensional ℂ H] {A : ℝ}


theorem velocity_grid (hu : Located u) {X : I → ℝ} (hA : 0 ≤ A)
    (hX : ∀ i, X i ∈ Set.Icc (0:ℝ) A) :
    ∑ i, ‖D.velocity g (u i) (X i)‖^2 ≤ budget A G g :=
  (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (D.velocity_bound g _ (hX i).1 (hX i).2) 2)).trans (D.scaled_slope g hu hA)

theorem velocity_integrable (hu : Located u) {X : I → ℝ} (hA : 0 ≤ A)
    (hX : ∀ i, X i ∈ Set.Icc (0:ℝ) A) (i : I) :
    Integrable (fun g => ‖D.velocity g (u i) (X i)‖^2) seeds := by
  refine (budget_int A G).mono'
    ((continuous_pow 2).comp_stronglyMeasurable (D.velocity_measurable (u i) (X i)).norm).aestronglyMeasurable
    (Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (single_le_sum (f := fun j => ‖D.velocity g (u j) (X j)‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (D.velocity_grid g hu hA hX)

theorem derivative_sum (hu : Located u) {X : I → ℝ}
    (hX : ∀ i, X i ∈ Set.Icc (0:ℝ) (√M)) :
    (∑ i, ∫ g, ‖deriv (fun y => D.out g (u i) y 1) (X i)‖^2 ∂seeds) ≤ growth (√M) G := by
  change (∑ i, ∫ g, ‖D.velocity g (u i) (X i)‖^2 ∂seeds) ≤ _
  rw [← budget_mean,← integral_finsetSum _ fun i _ =>
    D.velocity_integrable hu (Real.sqrt_nonneg _) hX i]
  exact integral_mono_of_nonneg (Eventually.of_forall (fun _ =>
    sum_nonneg fun _ _ => sq_nonneg _)) (budget_int _ _)
    (Eventually.of_forall fun g => D.velocity_grid g hu (Real.sqrt_nonneg _) hX)

#print axioms velocity_integrable
#print axioms derivative_sum

end Setting
end Lines
end QuantumLearning.Stationary
