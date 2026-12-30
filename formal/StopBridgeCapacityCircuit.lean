import StopBridgeCapacityCriterion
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
def link (V : Matrix (D × R) A ℂ) (T : Matrix B (D × R) ℂ) :
    Matrix B (Entry D A) ℂ :=
  Matrix.of fun b j => ∑ r, T b (j.1.1,r) * V (j.1.2,r) j.2

omit [DecidableEq B] [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq D] in
theorem link_plug (V : Matrix (D × R) A ℂ) (T : Matrix B (D × R) ℂ)
    (U : Mat D) :
    plug (link V T) U = T * (channelTail U * V) := by
  ext i j
  simp [link,plug,channelTail,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,Matrix.one_apply,mul_ite,ite_mul,
    Finset.sum_mul,Finset.mul_sum,choiKet]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem link_normal {V : Matrix (D × R) A ℂ} {T : ι → Matrix B (D × R) ℂ}
    (hv : Vᴴ * V = 1) (ht : ∑ i, (T i)ᴴ * T i = 1) :
    Normalized (fun i => one (link V (T i))) :=
  circuit_valid ⟨R,ι,V,T,hv,ht⟩

omit [DecidableEq A] [DecidableEq B] [Fintype B] [DecidableEq D] in
theorem linked_state (V : Matrix (D × R) A ℂ) (T : Matrix B (D × R) ℂ) (U : Mat D)
    (x : Ket A) :
    (one (link V T)).push (source U (state x)) =
      state (WithLp.toLp 2 ((T * (channelTail U * V)) *ᵥ x.ofLp)) := by
  rw [direct,plug_state,link_plug]

#print axioms link_plug
#print axioms link_normal
#print axioms linked_state
end Phase.MemorySchedule.Capacity
