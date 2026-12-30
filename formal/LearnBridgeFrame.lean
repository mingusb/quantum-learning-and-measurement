import LearnBridgeSchurPower
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Diagonalizing the second moment at the first site
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Law X} {Q : Law Y} {a u : X → E} {b : Y → E} {r c : ℝ}

open InnerProductSpace

omit [FiniteDimensional ℝ E]

def moment (P : Law X) (a : X → E) : Module.End ℝ E :=
  ∑ x, P.p x • (rankOne ℝ (a x) (a x)).toLinearMap

theorem moment_apply (P : Law X) (a : X → E) (v : E) :
    moment P a v = vector P a (fun x => ⟪a x,v⟫) := by
  simp only [moment, vector, Law.mix, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, rankOne_apply]

theorem moment_inner (P : Law X) (a : X → E) (v w : E) :
    ⟪moment P a v,w⟫ = P.avg (fun x => ⟪a x,v⟫ * ⟪a x,w⟫) := by
  rw [moment_apply, vector_inner]

theorem moment_symmetric (P : Law X) (a : X → E) : (moment P a).IsSymmetric := by
  intro v w
  change ⟪moment P a v,w⟫ = ⟪v,moment P a w⟫
  rw [real_inner_comm (moment P a w), moment_inner, moment_inner]
  exact P.avg_congr fun _ => mul_comm _ _

variable {I : Type*} [Fintype I]

structure Spectrum (P : Law X) (a : X → E) (I : Type*) [Fintype I] where
  e : OrthonormalBasis I ℝ E
  d : I → ℝ
  diag : ∀ i, moment P a (e i) = d i • e i

def spectrum (P : Law X) (a : X → E) : Spectrum P a (Fin (Module.finrank ℝ E)) :=
  let h := moment_symmetric P a
  ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl, fun i => h.apply_eigenvectorBasis rfl i⟩

namespace Spectrum
variable (A : Spectrum P a I)

theorem component (i : I) (v : E) :
    P.avg (fun x => ⟪a x,v⟫ * ⟪a x,A.e i⟫) = A.d i * ⟪v,A.e i⟫ := by
  rw [← moment_inner, moment_symmetric, A.diag, real_inner_smul_right]

theorem diagonal (v : E) :
    P.avg (fun x => ⟪a x,v⟫^2) = ∑ i, A.d i * ⟪v,A.e i⟫^2 := by
  simp_rw [sq]
  rw [← moment_inner, ← A.e.sum_inner_mul_inner (moment P a v) v]
  apply sum_congr rfl
  intro i _
  rw [moment_inner, A.component, real_inner_comm v (A.e i), mul_assoc]

def scale (m : I → ℝ) (v : E) := ∑ i, (m i * ⟪v,A.e i⟫) • A.e i

theorem scale_component (m : I → ℝ) (v : E) (i : I) :
    ⟪A.scale m v,A.e i⟫ = m i * ⟪v,A.e i⟫ := by
  classical
  simp only [scale, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp A.e.orthonormal,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

theorem scale_symmetric (m : I → ℝ) (v w : E) :
    ⟪A.scale m v,w⟫ = ⟪v,A.scale m w⟫ := by
  rw [scale, scale, sum_inner, inner_sum]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm w (A.e i)]
  ring

theorem scale_bound (m : I → ℝ) (hm : ∀ i, m i ^ 2 ≤ 1) (v : E) :
    ‖A.scale m v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← A.e.sum_sq_inner_left, ← A.e.sum_sq_inner_left v]
  apply sum_le_sum
  intro i _
  rw [A.scale_component, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (hm i)

end Spectrum

#print axioms moment_symmetric
#print axioms spectrum
#print axioms Spectrum.diagonal
#print axioms Spectrum.scale_bound

end QuantumLearning.ProductTest
