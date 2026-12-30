import StopBridgeCapacityPeel
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {H : Type} [Fintype H] {I : H → Type} [∀ h, Fintype (I h)]
  {X : H → Params p → Ket A}
variable {u : List ℕ} {P : H → Ω → Params p → ℝ}
theorem observe_last (hx : Scheduled p u X)
    (hp : ∀ h, Plan (Star.U p) Ω [] (state ∘ X h) (P h)) :
    Observed u (marginal P) := by
  classical
  choose C hc he using fun h => (hp h).terminal
  have hs := refine_query (k:=0) C hx hc (by simp)
  let r (z : Σ h, Labels (C h)) := z.2.1
  have hr := hs.observe (Reporting.forget r)
  convert hr using 1
  funext y θ
  rw [marginal,recordLaw,Fintype.sum_sigma]
  refine sum_congr rfl fun h _ => ?_
  rw [he h,finalLaw,refine_mass]
  change _ = ∑ z : Σ i, (C h i).aux,
    (if z.1 = y then (1:ℝ) else 0) * ‖amplitude (Star.U p) (X h) (C h z.1) z.2 θ‖^2
  rw [Fintype.sum_sigma,sum_eq_single y]
  · simp
  · exact fun i _ hi => by simp [hi]
  exact fun h => False.elim (h (mem_univ _))

theorem observe_step (hx : Scheduled p u X)
    (hp : ∀ h, Plan (Star.U p) Ω (k::ks) (state ∘ X h) (P h)) :
    ∃ (K : Type) (_ : Fintype K) (Y : K → Params p → Cells k)
      (Q : K → Ω → Params p → ℝ), Scheduled p (u ++ [k]) Y ∧
      (∀ j, Plan (Star.U p) Ω ks (state ∘ Y j) (Q j)) ∧
      marginal P = marginal Q := by
  choose I hI C T hc ht he using fun h => (hp h).peel
  choose Q hq hr using fun h i => (ht h i).refinement (C h i)
  have hY := refine_query (k:=k) C hx hc (by simp [Direction])
  refine ⟨Σ h, Labels (C h),inferInstance,refineAmp C X,fun j => Q j.1 j.2.1 j.2.2,hY,fun j => hq j.1 j.2.1 j.2.2,?_⟩
  rw [← flatten (fun h => fun z : Labels (C h) => Q h z.1 z.2)]
  apply congrArg marginal
  funext h
  rw [he h,← flatten (Q h)]
  exact congrArg marginal (funext (hr h))

#print axioms observe_last
#print axioms observe_step
end Phase.MemorySchedule.Capacity
