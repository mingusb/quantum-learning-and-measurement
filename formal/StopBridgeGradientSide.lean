import StopBridgeGradientKernel
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace Gradient
open StopHull StopTail
variable {E α β Ω ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Ω]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {Z : Ω → ℝ}
  {g : E →L[ℝ] ℝ} {T : Layout E}
open Reference
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (R : Reference (ℝ × (κ → ℝ)) Ω)
open MeasurablePolicy.Secant.Menu (CompactMenus)
open MeasurablePolicy.Secant.Menu.Ordered.Feed (laboratory)
variable {I : Type} {σ : I → Segment (ℝ × (κ → ℝ))} (S : Declared.Schedules I)

theorem calibrated_solution (hr : ∀ i, DifferentiableAt ℝ (R.Q i) 0)
    (hb : R.Blind) (h : CompactMenus σ) :
    ∃ p, IsLeast (Set.range (objective R (S.value σ))) p ∧
      ((p = 0 ∧ variances (R.Adaptive (laboratory σ S)) (target (κ → ℝ)) = ∅) ∨
       (0 < p ∧ IsGreatest (precisions (R.Adaptive (laboratory σ S)) (target (κ → ℝ))) p ∧
         p ∈ precisions (Draw (R.Paired (S.simple σ))) (target (κ → ℝ)))) :=
  ⟨_,target_value R hb (S.supports σ),calibrated S R hr h target_nonzero⟩

theorem no_gain (hb : R.Blind) (σ : I → Segment (ℝ × (κ → ℝ))) :
    unitPrecision (target (κ → ℝ)) (fun v => R.info v + S.value σ v) =
      unitPrecision (target (κ → ℝ)) (S.value σ) ↔
    ∃ u, (∀ w, S.value σ (1,-u) ≤ S.value σ (1,-w)) ∧ fisher R *ᵥ u = 0 :=
  unchanged R hb (S.supports σ)

#print axioms calibrated_solution
#print axioms no_gain
end Gradient
end QuantumLearning.StopBridge
