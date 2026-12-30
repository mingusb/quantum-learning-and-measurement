import LearnBridgeTransform
import BlockCubature

/-!
# Exact finite-outcome measurements for prescribed directional tests

Apply finite-dimensional integration to the entire matrix of each
exponential moment. This replaces the continuum of matrix outcomes
before seeing the true state. All identities hold on all input states.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {ι : Type*} [Fintype ι] {Ω V : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem joint_quadrature (F : ι → Ω → V) (h : ∀ j, Integrable (F j) μ) :
    ∃ n : ℕ, ∃ (b : Fin n → Ω) (w : Fin n → ℝ), (∀ y, 0 ≤ w y) ∧
      ∀ j, ∑ y, w y • F j (b y) = ∫ x, F j x ∂μ := by
  classical
  let G := fun x j => F j x
  let S := ContinuousLinearMap.single ℝ (fun _ : ι => V)
  have hg : Integrable G μ := by
    have he : G = fun x => ∑ j, S j (F j x) := by
      funext x i
      simp [G, S, Pi.single_apply]
    rw [he]
    exact integrable_finsetSum _ fun j _ => (S j).integrable_comp (h j)
  obtain ⟨n, b, w, hw, _, he⟩ := Cubature.quadrature hg
  refine ⟨n, b, w, hw, ?_⟩
  intro j
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => V) j
  have hh := congrArg L he
  rw [map_sum, ← L.integral_comp_comm hg] at hh
  simp only [map_smul] at hh
  exact hh

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem finite_shell (t i : ℕ) (v : ι → Vec D) (s : ι → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) (hs : ∀ j, s j ≤ 1/4) :
    ∃ n : ℕ, ∃ (G : Fin n → Mat D) (E : Fin n → Mat (Fin t → D)),
      (∀ y, 0 ≤ G y) ∧ (∀ y, 0 ≤ E y) ∧ (∑ y, E y = shell D t i) ∧
      ∀ j, ∑ y, Real.exp (s j * mass (ray (v j)) (G y)) • E y =
        ((1 - s j)⁻¹ ^ (i+1)) • (shell D t i *
          copies t (turn (ray (v j)) (Complex.ofReal ((1 - s j)⁻¹)))) := by
  let F : Option ι → Grid D (i+1) → Mat (Fin t → D)
    | none => density t i
    | some j => fun x => Real.exp (s j * mass (ray (v j)) (gram x)) • density t i x
  have h : ∀ j, Integrable (F j) (ginibre D (i+1)) := by
    rintro (_ | j)
    · exact density_int D t i
    · exact density_moment_int t i (ray_projection (hv j)) (hs j)
  obtain ⟨n, b, w, hw, he⟩ := joint_quadrature F h
  refine ⟨n, fun y => gram (b y), fun y => w y • density t i (b y),
    fun _ => gram_nonneg _, fun y => smul_nonneg (hw y) (density_nonneg t i _),
    (he none).trans (density_total D t i), ?_⟩
  intro j
  refine Eq.trans ?_ ((he (some j)).trans (density_moment t i (hv j) (hs j)))
  exact sum_congr rfl fun y _ => smul_comm _ _ _

#print axioms joint_quadrature
#print axioms finite_shell

end QuantumLearning.Block.Learn
