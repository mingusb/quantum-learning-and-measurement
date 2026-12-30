import ResetBridgeOutputGeneral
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

omit [Fintype n] [DecidableEq n] in
theorem matches_local (hg : Sensor g B) (R : Paths n a a ω m) :
    Matches R f g ↔ Local f (gateOp (g 0)) (gateDelta B) (repeatOutput R) := by
  let F := fun V => Radius.Slot.applyK (R (fun _ => V))
  have he : repeatOutput R = picture ∘ F := funext fun _ => (picture_apply _).symm
  rw [he,local_iff,Matches]
  apply and_congr
  · rw [LinearMap.ext_iff]
    exact forall_congr' fun X => by rw [gate_eval]; rfl
  exact forall_congr' fun i => forall_congr' fun X => by rw [gate_diff hg]; rfl

omit [Fintype n] [DecidableEq n] in
theorem normalized_gate (hg : Sensor g (tangent G))
    (he : ∀ i, (G i).IsHermitian) :
    gateOp (g 0) = LinearMap.id ∧ gateDelta (tangent G) = shifts G := by
  have hn : g 0 = 1 := hg.nominal
  constructor
  · refine LinearMap.ext fun X => ?_
    rw [gate_eval,hn,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    rfl
  funext i
  refine LinearMap.ext fun X => ?_
  rw [← gate_diff hg]
  exact (Queries.gate_partial hn he hg.diff i X).deriv

theorem gate_physical [Nonempty a] (hg : Sensor g B) :
    Gate cap m f g ↔ Physical cap m f (gateOp (g 0)) (gateDelta B) := by
  rw [physical_iff]
  simp only [Gate,Spec,matches_local hg]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.matches_local
#print axioms QuantumLearning.Reset.Output.normalized_gate
#print axioms QuantumLearning.Reset.Output.gate_physical
