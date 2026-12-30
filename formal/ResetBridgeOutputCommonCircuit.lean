import ResetBridgeOutputStart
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

theorem common_circuit (hm : 2 ≤ m) :
    ∃ (z w : ℕ) (R : Schedule Qubit Qubit Qubit m) (T : Schedule Qubit Unit Qubit m),
      Flexible Qubit Qubit (fun _ => z) R ∧ Flexible Qubit Qubit (fun _ => w) T ∧
      (∀ V, Vᴴ * V = 1 → sameGate R V = choiOp (echoTwo m V)) ∧
      (∀ V, source (sameGate T V) = echoTwoPlus (sameGate R V)) ∧
      ∀ (k : ℕ) (δ : ℝ), 0 < k → 0 ≤ δ →
        (∀ S : Simulator Qubit Unit Qubit, ∃ V, Around 1 δ V ∧
          stateScale m k δ / 38880 ≤ traceNorm (copies k (source (S.install m 1 V)) -
            copies k (source (sameGate T V))) / 2) ∧
        (∀ S : Simulator Qubit Qubit Qubit, ∃ V, Around 1 δ V ∧
          channelScale m k δ / 38880 ≤
            distance (many k (S.install m 1 V)) (many k (sameGate R V))) := by
  obtain ⟨z,w,R,T,hr,ht,he,hp⟩ := paired_layout (two_rotations m) (by omega)
  have hu (V : Mat Qubit) (hv : Vᴴ * V = 1) : sameGate R V = choiOp (echoTwo m V) := by
    rw [he,padded_reduced _ (powered_unitary hv _)]
    rfl
  refine ⟨z,w,R,T,hr,ht,hu,hp,fun k δ hk hd => ⟨fun S => ?_,fun S => ?_⟩⟩
  · obtain ⟨V,hv,hb,hh⟩ := obstruction_state hm hk hd S
    refine ⟨V,⟨hv,hb⟩,?_⟩
    rw [hp,hu V hv,echoTwoPlus_choi]
    exact hh
  · obtain ⟨V,hv,hb,hh⟩ := obstruction_channel hm hk hd S
    refine ⟨V,⟨hv,hb⟩,?_⟩
    rw [hu V hv]
    exact hh

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.common_circuit
