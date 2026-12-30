import ResetBridgeOutputObservable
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
open _root_.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Phase.Metrology
open NormedSpace
variable {X Y : Mat Qubit} {u t v : ℝ} {z : ℂ}
open _root_.Phase.Certification
variable {P Q : Mat (Qubit × Qubit)}

def reading (m : ℕ) (F : Operation (Qubit × Qubit) Qubit) (t : ℝ) :=
  statistic (F (choiOp (pureGate m 1 (turn echoPauliZ t))))

theorem linear_disk (hm : 2 ≤ m) (F : Operation (Qubit × Qubit) Qubit) (t : ℝ) :
    (reading m F t + reading m F (-t)) / 2 =
      (Real.cos ((m:ℝ)*t) : ℂ)^2 * reading m F 0 +
      (Real.sin ((m:ℝ)*t) : ℂ)^2 * statistic (F (choiOp echoPauliZ)) := by
  simp only [reading,pauli_z,echoTwo_pureGate_id hm]
  exact echoDisk (echoState_test F) m t

omit [Fintype a] in
theorem simulator_disk (hm : 2 ≤ m) (S : Simulator Qubit a Qubit)
    (F : Operation (Qubit × a) Qubit)
    (hf : ∀ X, Valid X → (F X).PosSemidef ∧ (F X).trace = 1) (t : ℝ) :
    let f := fun v => statistic (F (S.install m 1 (turn echoPauliZ v)))
    let z := statistic (F (S.response echoPauliZ))
    ‖z‖ ≤ 1 ∧ (f t + f (-t)) / 2 =
      (Real.cos ((m:ℝ)*t) : ℂ)^2 * f 0 + (Real.sin ((m:ℝ)*t) : ℂ)^2 * z := by
  obtain ⟨hx,ht⟩ := hf _ (S.valid echoPauliZ_unitary)
  refine ⟨statistic_disk hx ht,?_⟩
  have h := linear_disk hm (F.comp S.transform) t
  simp only [reading,LinearMap.comp_apply,S.linear] at h
  exact h

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.linear_disk
#print axioms QuantumLearning.Reset.Output.simulator_disk
