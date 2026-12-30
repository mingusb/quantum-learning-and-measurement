import StopBridgeCapacityControlled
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
variable {H : Type} [Fintype H] {r t s : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {X : H → Params r → Direction t → ℂ}
variable {Y : H → Params r → Direction 0 → ℂ}

theorem survival_report (Y : H → Params r → Direction 0 → ℂ) :
    report (fun j θ => state (WithLp.toLp 2 (Y j θ))) =
      (fun a θ => survivalLaw Y θ a) := by
  have hn (a θ) : ‖(WithLp.toLp 2 (Y a θ) : Cells 0)‖^2 = ‖Y a θ none‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_unique]
    rfl
  funext a θ
  cases a <;> simp only [report,Option.elim,state_trace,hn,survivalLaw]

theorem controlled_physical (hw : Wᴴ * W = 1) (hu : ∀ θ, (f θ)ᴴ * f θ = 1)
    (hy : Controlled (controlledGate W f) (ks ++ [k]) Y) :
    Physical f ks (fun a θ => survivalLaw Y θ a) := by
  rw [← survival_report]
  refine History.observe (k:=k) ?_ hu
  intro Ω _ b
  exact controlled_history hw hu hy b

#print axioms survival_report
#print axioms controlled_physical
end Phase.MemorySchedule.Capacity
