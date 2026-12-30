import ResetBridgeOutputGateTest
import StopBridgeFullCounts
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {g : (Fin p → ℝ) → Mat a} {B : Axis p → Mat a}
  {H : Fin p → Mat n} {G : Fin p → Mat a} {U : Mat n} {V : Mat a}
open Operations.Queries

theorem adjoint_sensor (hf : Sensor f A) :
    Sensor (fun θ => (f θ)ᴴ) (fun i => (A i)ᴴ) := by
  refine ⟨congrArg Matrix.conjTranspose hf.nominal,fun θ => ?_,fun i => dagger_diff (hf.diff i)⟩
  rw [conjTranspose_conjTranspose,reverse_unit (hf.unitary _)]

theorem transpose_sensor (hf : Sensor f A) :
    Sensor (fun θ => (f θ)ᵀ) (fun i => (A i)ᵀ) := by
  refine ⟨congrArg Matrix.transpose hf.nominal,fun θ => ?_,fun i => ?_⟩
  · rw [transpose_conjTranspose,← conjTranspose_transpose,← Matrix.transpose_mul,
      reverse_unit (hf.unitary _),Matrix.transpose_one]
  exact matrix_action (transposeMap n) (hf.diff i)

theorem conjugate_sensor (hf : Sensor f A) :
    Sensor (fun θ => (f θ).map star) (fun i => (A i).map star) := by
  simpa only [conjTranspose_transpose] using transpose_sensor (adjoint_sensor hf)

theorem gate_counts_iff {g : (Fin p → ℝ) → Mat n} {B : Axis p → Mat n}
    (hg : Sensor g B) :
    m ∈ gateCounts f g ↔ Joint m f (gateOp (g 0)) (gateDelta B) := by
  rw [joint_iff]
  simp only [gateCounts,Set.mem_ofPred_eq,Requests,gate_diff hg]
  constructor
  · rintro ⟨h,_,K,hk,hz,hd⟩
    exact ⟨h,_,K,hk,LinearMap.ext fun X => (hz X).trans (gate_eval _ X).symm,hd⟩
  rintro ⟨h,_,K,hk,hz,hd⟩
  exact ⟨h,_,K,hk,fun X => (LinearMap.congr_fun hz X).trans (gate_eval _ X),hd⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.adjoint_sensor
#print axioms QuantumLearning.Reset.Output.transpose_sensor
#print axioms QuantumLearning.Reset.Output.conjugate_sensor
#print axioms QuantumLearning.Reset.Output.gate_counts_iff
