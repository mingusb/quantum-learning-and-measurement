import CombFactorResult
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Maximizing a possibly singular concave quadratic

Finite-dimensional duality gives a solution of the normal equations
as soon as the linear term vanishes on the kernel. No invertibility
or compactness of the parameter space is required.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open Module
variable {E : Type} [AddCommGroup E] [Module ℝ E]

structure QuadraticDesign (f : E → ℝ) where
  L : Dual ℝ E
  B : E →ₗ[ℝ] Dual ℝ E
  formula : ∀ x, f x = 2 * L x - B x x
  symmetric : ∀ x y, B x y = B y x
  positive : ∀ x, 0 ≤ B x x
  null : ∀ x, B x x = 0 → L x = 0

namespace QuadraticDesign

variable {f : E → ℝ} (q : QuadraticDesign f)

theorem chord (x y : E) (a b : ℝ) (hab : a + b = 1) :
    f (a • x + b • y) =
      a * f x + b * f y + a * b * q.B (x-y) (x-y) := by
  simp only [q.formula, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, q.symmetric y x]
  linear_combination -(a * q.B x x + b * q.B y y) * hab

include q in
theorem concave : ConcaveOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  rw [q.chord x y a b hab, smul_eq_mul, smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hb) (q.positive _))

variable [FiniteDimensional ℝ E]

theorem normal : ∃ y : E, ∀ x, q.B x y = q.L x := by
  have hr : q.L ∈ LinearMap.range q.B.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    exact q.null x (by rw [LinearMap.mem_ker.mp hx, LinearMap.zero_apply])
  obtain ⟨φ,hφ⟩ := hr
  obtain ⟨y,rfl⟩ := (Module.evalEquiv ℝ E).surjective φ
  exact ⟨y, fun x => DFunLike.congr_fun hφ x⟩

theorem maximum : ∃ y : E, (∀ x, q.B x y = q.L x) ∧
    (∀ x, f y - f x = q.B (x-y) (x-y)) ∧ IsGreatest (Set.range f) (f y) := by
  obtain ⟨y, hy⟩ := q.normal
  have he (x : E) : f y - f x = q.B (x-y) (x-y) := by
    simp only [q.formula, map_sub, LinearMap.sub_apply, q.symmetric y x, hy]
    ring
  refine ⟨y,hy,he,Set.mem_range_self _,?_⟩
  rintro _ ⟨x,rfl⟩
  exact sub_nonneg.mp ((he x).symm ▸ q.positive (x-y))

end QuadraticDesign
end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.QuadraticDesign.concave
#print axioms QuantumLearning.CombFactor.QuadraticDesign.maximum
