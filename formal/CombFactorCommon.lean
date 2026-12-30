import CombFactorCost
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Uniform polynomial data for each rectangular rational gate
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate

open Polynomial
variable {A B : Type} [Fintype A] [Fintype B]

private theorem cancel_denominator {x y w : ℂ} (h : y * w ≠ 0) :
    x / y = (y * w)⁻¹ * (x * w) := by
  obtain ⟨hy, hw⟩ := mul_ne_zero_iff.mp h
  field_simp

theorem common_scalar {I : Type} [Fintype I] {f : I → ℂ → ℂ}
    (h : ∀ i, DiskRational (f i)) :
    ∃ (Q : ℂ[X]) (P : I → ℂ[X]), (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
      ∀ z : ℂ, Q.eval z ≠ 0 → ∀ i, f i z = (Q.eval z)⁻¹ * (P i).eval z := by
  classical
  choose p q hq he using h
  let Q := ∏ i, q i
  let r := fun i : I => ∏ k ∈ univ.erase i, q k
  have hQr (i : I) : Q = q i * r i := (mul_prod_erase _ q (mem_univ _)).symm
  refine ⟨Q, fun i => p i * r i, ?_, ?_⟩
  · intro z hz
    unfold Q
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => hq i z hz
  · intro z hz i
    rw [hQr i, eval_mul] at hz
    rw [he i z, hQr i, eval_mul, eval_mul]
    exact cancel_denominator hz

theorem common_denominator {U : ℂ → Matrix B A ℂ}
    (h : ∀ i j, DiskRational (fun z => U z i j)) :
    ∃ (n : ℕ) (Q : ℂ[X]) (P : Matrix B A ℂ[X]),
      Q.natDegree ≤ n ∧ (∀ i j, (P i j).natDegree ≤ n) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
      ∀ z : ℂ, Q.eval z ≠ 0 → U z = (Q.eval z)⁻¹ • value P z := by
  obtain ⟨Q, p, hq, he⟩ := common_scalar (f := fun ij : B × A => fun z => U z ij.1 ij.2)
    (fun ij => h ij.1 ij.2)
  let M := univ.sup (fun k : B × A => (p k).natDegree)
  have hM (k : B × A) : (p k).natDegree ≤ M := le_sup (f := fun i => (p i).natDegree) (mem_univ k)
  refine ⟨max Q.natDegree M, Q, Matrix.of (fun i j => p (i,j)), le_max_left _ _,
    fun i j => (hM (i,j)).trans (le_max_right _ _), hq, ?_⟩
  intro z hz
  ext i j
  exact he z hz (i,j)

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.common_denominator

