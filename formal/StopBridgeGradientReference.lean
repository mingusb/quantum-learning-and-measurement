import StopBridgeGradientPrecision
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
variable [FiniteDimensional ℝ E] {A D : Procedures E} {F : E → ℝ}
  {K : Set (E →L[ℝ] ℝ)}
open MeasurablePolicy.Secant.Menu (CompactMenus)
open MeasurablePolicy.Secant.Menu.Ordered.Feed (laboratory Realizable)
variable {I : Type} {σ : I → Segment E} (S : Declared.Schedules I)

omit [FiniteDimensional ℝ E] in
theorem paired (R : Reference E Ω) (hr : ∀ i, DifferentiableAt ℝ (R.Q i) 0)
    (hd : Regular D) : Regular (R.Paired D) := by
  intro W _ P hp
  cases hp with
  | pair h =>
    rintro ⟨i,z⟩
    exact (hr i).mul (hd h z)

theorem permits (σ : I → Segment E) : Includes (laboratory σ S) (S.simple σ) := by
  rintro Z _ P ⟨l,hl,T,ht,hp⟩
  exact Realizable.lift ⟨Unit,inferInstance,inferInstance,1,PosSemidef.one,by simp,
    MeasurablePolicy.Schedules.Program.finite
      (Declared.from_archive (Declared.flexible_includes σ) hp.starts ht hl)⟩

theorem calibrated (R : Reference E Ω) (hr : ∀ i, DifferentiableAt ℝ (R.Q i) 0)
    (h : CompactMenus σ) (hg : g ≠ 0) :
    let F := fun v => R.info v + S.value σ v
    (unitPrecision g F = 0 ∧ variances (R.Adaptive (laboratory σ S)) g = ∅) ∨
    (0 < unitPrecision g F ∧
      IsGreatest (precisions (R.Adaptive (laboratory σ S)) g) (unitPrecision g F) ∧
      unitPrecision g F ∈ precisions (Draw (R.Paired (S.simple σ))) g) :=
  sharp (R.benchmark (MeasurablePolicy.Secant.Menu.Ordered.Feed.benchmark S h) (permits S σ))
    (paired R hr (sign S σ)) hg

#print axioms paired
#print axioms permits
#print axioms calibrated
end Gradient
end QuantumLearning.StopBridge
