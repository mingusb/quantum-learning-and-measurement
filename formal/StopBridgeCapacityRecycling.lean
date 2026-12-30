import StopBridgeCapacityOneMap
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
variable {H : Type} [Fintype H] {m r h : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {M : Matrix (Fin h) (Direction p) ℝ}
def recycling (U : Mat D) (W : Matrix (D × R) (Direction p) ℂ) :=
  unlabelled (fun i => link (encode U W) (rebound none W i))

theorem recycling_normal {U : Mat D} (hu : Uᴴ * U = 1) (hw : Wᴴ * W = 1) :
    Normalized (fun _ : Unit => recycling U W) :=
  unlabelled_normal (link_normal (column_iso (inverse_tensor_isometry hu) hw)
    (rebound_complete none hw))

theorem outgoing_isometry {U X : Mat D} (hu : Uᴴ * U = 1) (hx : Xᴴ * X = 1)
    (hw : Wᴴ * W = 1) :
    (outgoing U X W)ᴴ * outgoing U X W = 1 := by
  have hf : (X ⊗ₖ (1 : Mat R))ᴴ * (X ⊗ₖ (1 : Mat R)) = 1 := by
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      hx,Matrix.one_mul,Matrix.one_kronecker_one]
  exact column_iso hf (column_iso (inverse_tensor_isometry hu) hw)

theorem recycling_push (U X : Mat D) (V : H → Direction p → ℂ) :
    (recycling U W).push (source X (∑ i, state (WithLp.toLp 2 (V i)))) =
      ∑ a : H × Option (D × R), state (WithLp.toLp 2
        (rebound none W a.2 *ᵥ outgoing U X W *ᵥ V a.1)) := by
  rw [evaluated_decompose,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j, link (encode U W) (rebound none W j) *
      source X (state (WithLp.toLp 2 (V i))) *
      (link (encode U W) (rebound none W j))ᴴ) = _
  refine sum_congr rfl fun j _ => ?_
  rw [plug_state,link_plug,← Matrix.mulVec_mulVec]
  rfl

#print axioms recycling_normal
#print axioms recycling_push
end Phase.MemorySchedule.Capacity
