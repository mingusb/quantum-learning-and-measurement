import StopBridgeCapacityTotal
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
variable {H : Type} [Fintype H] {Y : H → Params p → Direction 0 → ℂ}
theorem star_transfer (hy : Controlled (Star.test p) (ks ++ [0]) Y) :
    Physical (Star.U p) ks (fun a θ => ‖Y a θ none‖^2) := by
  let Z (a : H) (θ : Params p) := state (WithLp.toLp 2 (Y a θ))
  have he (a θ) : (Z a θ).trace.re = ‖Y a θ none‖^2 := by
    unfold Z
    rw [state_trace,EuclideanSpace.norm_sq_eq,Fintype.sum_unique]
    rfl
  have hm (θ) : ∑ a, (Z a θ).trace.re = 1 := by
    have ht := (Star.to_schedule hy).track.mass θ
    simpa only [Z,state_trace] using ht
  have hp : Physical (Star.U p) ks (fun a θ => (Z a θ).trace.re) := by
    refine History.total (k:=0) ?_ (Star.sensor p).unitary hm
    intro Ω _ b
    exact controlled_history (Star.workspace_iso p) (Star.sensor p).unitary hy b
  simpa only [he] using hp

#print axioms star_transfer
end Phase.MemorySchedule.Capacity
