import ResetBridgeOutputUnitaryCut
import ResetBridgeRecordRecovery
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
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}
open Reuse.Records
abbrev Branch (n a b : Type) := b × Entry n a

def action (M : ι → Matrix b (Entry n a) ℂ) : Action n a b ι := fun i =>
  { toFun := fun V => M i * channelEmbed V
    map_add' := by
      intro V Z
      have h : channelEmbed (a := a) (V + Z) = channelEmbed V + channelEmbed Z := by
        ext u x
        by_cases hu : u.2.2 = x <;> simp [channelEmbed,hu]
      rw [h,Matrix.mul_add]
    map_smul' := by
      intro c V
      have h : channelEmbed (a := a) (c • V) = c • channelEmbed V := by
        ext u x
        simp [channelEmbed]
      rw [h,Matrix.mul_smul,RingHom.id_apply] }

omit [Fintype b] [DecidableEq b] [Fintype ι] in
theorem wire_action (M : ι → Matrix b (Entry n a) ℂ) (i : ι) :
    wire (action M) i = M i := by
  ext z u
  simp [wire,action,channelEmbed,unitWire,Matrix.single_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,ite_and]

omit [Fintype b] [DecidableEq b] [Fintype ι] in
theorem action_wire (L : Action n a b ι) : action (wire L) = L := by
  funext i
  exact LinearMap.ext (wire_apply L i)

theorem key_action (M : StopBridge.Operation (Entry n a) b) :
    key (action M.op) = M.pull 1 := by
  simp only [key,wire_action,StopBridge.Operation.pull,Matrix.mul_one]

def input (V : Mat n) (X : Mat a) := channelEmbed V * X * (channelEmbed V)ᴴ

omit [DecidableEq b] [Fintype b] [DecidableEq n] in
theorem action_map (M : StopBridge.Operation (Entry n a) b) (V : Mat n) (X : Mat a) :
    channelMap (fun i => action M.op i V) X = M.push (input V X) := by
  simp [input,channelMap,action,StopBridge.Operation.push,Matrix.mul_assoc]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.wire_action
#print axioms QuantumLearning.Reset.Output.action_wire
#print axioms QuantumLearning.Reset.Output.key_action
#print axioms QuantumLearning.Reset.Output.action_map
