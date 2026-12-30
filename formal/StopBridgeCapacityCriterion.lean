import StopBridgeCapacityMeasure
import StopBridgeSlotMachine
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
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
theorem normalized_of_transpose
    (h : Slot.Preserves (Slot.applyK (wires C))) : Normalized C := by
  intro K hk X
  refine Matrix.induction_on' X ?_ ?_ ?_
  · simp
  · intro X Y hX hY
    rw [Matrix.kronecker_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,hX,hY]
  intro a b z
  rw [show Matrix.single a b z = z • (Matrix.single a b 1 : Mat A) by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]]
  rw [kronecker_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
    trace_unit,h K hk]
  congr 1
  conv_rhs => rw [← Matrix.one_mul (Matrix.single a b (1:ℂ)),Matrix.trace_mul_comm,
    Matrix.trace_single_mul,one_smul]

theorem criterion :
    Normalized C ↔ Slot.Preserves (Slot.applyK (wires C)) :=
  ⟨Normalized.preserves,normalized_of_transpose⟩

def circuit (S : Simulator D A B) (i : S.κ) : Operation (Entry D A) B :=
  one (Matrix.of fun b j => S.wire i (b,j.2) j.1)

omit [Fintype A] [DecidableEq B] in
theorem circuit_map (S : Simulator D A B) :
    Slot.applyK (wires (circuit S)) = S.transform := by
  ext X a b
  rw [Slot.applyK_eval]
  change (∑ z : Σ _ : S.κ, Unit, S.wire z.1 * X * (S.wire z.1)ᴴ) a b = _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_unique]
  rfl

theorem circuit_valid (S : Simulator D A B) : Normalized (circuit S) := by
  rw [criterion,circuit_map]
  exact Slot.machine_preserves _

#print axioms criterion
#print axioms circuit_map
#print axioms circuit_valid
end Phase.MemorySchedule.Capacity
