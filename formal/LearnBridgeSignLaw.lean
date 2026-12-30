import LearnBridgeFiniteLaw
import LearnBridgeGaussianSigns
import BlockCubature
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A finite ensemble reproducing all Gaussian sign covariances
-/

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem sign_law {a : X → E} {b : Y → E}
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1) :
    ∃ (m : ℕ) (R : Law (Fin m)) (f : Fin m → X → ℝ) (g : Fin m → Y → ℝ),
      (∀ i x, |f i x| ≤ 1) ∧ (∀ i y, |g i y| ≤ 1) ∧
      ∀ x y, R.avg (fun i => f i x * g i y) =
        Real.exp (-1) * Real.sinh ⟪a x,b y⟫ := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let F : E → X × Y → ℝ := fun z p => signTest z (a p.1) * signTest z (b p.2)
  have hi : Integrable F (stdGaussian E) :=
    integrable_pi_iff.mpr fun p => sign_cov_int (ha p.1) (hb p.2)
  obtain ⟨m, z, w, hw, hs, he⟩ := Block.Cubature.quadrature hi
  let R : Law (Fin m) := ⟨w, hw, hs⟩
  refine ⟨m, R, fun i x => signTest (z i) (a x), fun i y => signTest (z i) (b y),
    fun i x => sign_bound (ha x) _, fun i y => sign_bound (hb y) _, ?_⟩
  intro x y
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X × Y => ℝ) (x,y)
  have hh := congrArg L he
  rw [map_sum, ← L.integral_comp_comm hi] at hh
  simp only [map_smul] at hh
  exact hh.trans (sign_cov (a x) (b y))

theorem self_sinh (x : ℝ) : x^2 ≤ x * Real.sinh x := by
  rw [sq]
  rcases le_total 0 x with h | h
  · exact mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr h) h
  · exact mul_le_mul_of_nonpos_left (Real.sinh_le_self_iff.mpr h) h

theorem paired_sign_test {a : X → E} {b : Y → E} (P : Law X) (Q : Law Y)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1)
    {c : ℝ} (hc : ∀ (f : X → ℝ) (g : Y → ℝ),
      (∀ x, |f x| ≤ 1) → (∀ y, |g y| ≤ 1) →
      P.avg (fun x => Q.avg (fun y => ⟪a x,b y⟫ * (f x * g y))) ≤ c) :
    P.avg (fun x => Q.avg (fun y => ⟪a x,b y⟫^2)) ≤ Real.exp 1 * c := by
  obtain ⟨m, R, f, g, hf, hg, h⟩ := sign_law ha hb
  have he := R.upper (f := fun i =>
    P.avg (fun x => Q.avg (fun y => ⟪a x,b y⟫ * (f i x * g i y))))
      (fun i => hc _ _ (hf i) (hg i))
  rw [R.comm] at he
  simp_rw [R.comm Q, R.left, h] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (Real.exp_pos 1).le)
  rw [← P.left]
  apply P.mono
  intro x
  rw [← Q.left]
  apply Q.mono
  intro y
  rw [mul_left_comm, ← mul_assoc (Real.exp 1), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]
  exact self_sinh _

#print axioms sign_law
#print axioms paired_sign_test

end QuantumLearning.ProductTest
