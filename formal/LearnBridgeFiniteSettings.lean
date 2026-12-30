import LearnBridgeConfidence

/-!
# Extracting a finite list of settings from finite metric nets
-/

open Finset
noncomputable section
namespace QuantumLearning.Calibration
open ProductTest

variable {n m : ℕ} {γ ε : ℝ} {X S : Type*}
variable {d : X → X → ℝ} {p : S → X → Set.Icc (0:ℝ) 1}

def Covered (d : X → X → ℝ) :=
  ∀ γ > 0, ∃ A : Finset X, ∀ x : X, ∃ y ∈ A, d x y ≤ γ

def Contractive (p : S → X → Set.Icc (0:ℝ) 1) (d : X → X → ℝ) :=
  ∀ s x y, |(p s x).val - (p s y).val| ≤ d x y

def Resolves (p : S → X → Set.Icc (0:ℝ) 1) (d : X → X → ℝ) :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y, (∀ s, |(p s x).val - (p s y).val| ≤ δ) → d x y ≤ ε

def witness (p : S → X → Set.Icc (0:ℝ) 1) (γ : ℝ) (x y : X) (s : S) :=
  |(p s x).val - (p s y).val| ≤ 4*γ →
  ∀ t, |(p t x).val - (p t y).val| ≤ 4*γ

theorem pair_setting [Nonempty S] (p : S → X → Set.Icc (0:ℝ) 1) (γ : ℝ) (x y : X) :
    ∃ s, witness p γ x y s := by
  by_cases h : ∀ t, |(p t x).val - (p t y).val| ≤ 4*γ
  · exact ⟨Classical.arbitrary S, fun _ => h⟩
  push Not at h
  obtain ⟨s,hs⟩ := h
  exact ⟨s, fun he => (hs.not_ge he).elim⟩

theorem finite_settings [Nonempty S] (p : S → X → Set.Icc (0:ℝ) 1) (γ : ℝ) (A : Finset X) :
    ∃ m : ℕ, ∃ tests : Fin m → S, ∀ x ∈ A, ∀ y ∈ A, ∃ i, witness p γ x y (tests i) := by
  choose selected h using pair_setting p γ
  let e := (Fintype.equivFin (↥A × ↥A)).symm
  refine ⟨_, fun i => selected (e i).1 (e i).2, ?_⟩
  intro x hx y hy
  obtain ⟨i,hi⟩ := e.surjective (⟨x,hx⟩,⟨y,hy⟩)
  refine ⟨i, ?_⟩
  simpa only [hi] using h x y

#print axioms finite_settings

end QuantumLearning.Calibration
