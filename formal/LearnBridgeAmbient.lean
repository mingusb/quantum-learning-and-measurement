import LearnBridgeChoice

/-!
# Finite first-coordinate tests in an arbitrary real inner product space
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Law X} {Q : Law Y} {a u : X → E} {b : Y → E} {r c : ℝ}


theorem bilinear (P : Law X) (Q : Law Y)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1)
    (hc : ∀ (f : X → ℝ) (g : Y → ℝ),
      (∀ x, |f x| ≤ 1) → (∀ y, |g y| ≤ 1) →
      P.avg (fun x => Q.avg (fun y => ⟪a x,b y⟫ * (f x * g y))) ≤ c) :
    energy P Q a b ≤ Real.exp 1 * c := by
  let V := Submodule.span ℝ (Set.range a ∪ Set.range b)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ
    ((Set.finite_range _).union (Set.finite_range _))
  let a' : X → V := fun x => ⟨a x, Submodule.subset_span (Or.inl (Set.mem_range_self x))⟩
  let b' : Y → V := fun y => ⟨b y, Submodule.subset_span (Or.inr (Set.mem_range_self y))⟩
  exact paired_sign_test (a := a') (b := b') P Q ha hb hc

theorem choose (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1)
    (hr : 0 < r) (he : energy P Q a b = r) :
    ∃ f : X → ℝ, (∀ x, |f x| ≤ 1) ∧ 0 < ‖vector P a f‖ ∧
      r * (r + ‖vector P a f‖^2) <
        (4 * Real.exp 1) * Q.avg (fun y => ⟪vector P a f,b y⟫^2) := by
  let V := Submodule.span ℝ (Set.range a ∪ Set.range b)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ
    ((Set.finite_range _).union (Set.finite_range _))
  let a' : X → V := fun x => ⟨a x, Submodule.subset_span (Or.inl (Set.mem_range_self x))⟩
  let b' : Y → V := fun y => ⟨b y, Submodule.subset_span (Or.inr (Set.mem_range_self y))⟩
  obtain ⟨f, hf, hp, hh⟩ := pick_endpoint (P := P) (Q := Q) (a := a') (b := b') ha hb hr he
  have h : V.subtypeₗᵢ (vector P a' f) = vector P a f := by
    simp only [vector, Law.mix, map_sum, map_smul]
    rfl
  refine ⟨f, hf, ?_⟩
  rw [← h]
  exact ⟨hp, hh⟩

#print axioms bilinear
#print axioms choose

end QuantumLearning.ProductTest
