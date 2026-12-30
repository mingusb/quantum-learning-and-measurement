import ResetBridgeOutputDetector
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

def angle (m : ℕ) (δ : ℝ) := min δ (1 / (2*(m : ℝ)))

def triple (m : ℕ) (δ : ℝ) (t : ℝ) :=
  t = 0 ∨ t = angle m δ ∨ t = -angle m δ

theorem triple_ball (hm : 2 ≤ m) (hd : 0 ≤ δ) (ht : triple m δ t) :
    Around 1 δ (turn echoPauliZ t) := by
  rw [pauli_z]
  refine ⟨echoZ_unitary t,(echoZ_ball t).trans ?_⟩
  have h := echoTwo_cutoff hm hd
  rcases ht with rfl|rfl|rfl
  · simpa only [abs_zero] using hd
  · rw [angle,abs_of_nonneg h.1]
    exact h.2.1
  rw [abs_neg,angle,abs_of_nonneg h.1]
  exact h.2.1

theorem triple_error (hm : 2 ≤ m) (hd : 0 ≤ δ)
    (F : Operation (Qubit × Qubit) Qubit)
    (hf : ∀ V : Mat Qubit, Vᴴ * V = 1 →
      (F (choiOp V)).PosSemidef ∧ (F (choiOp V)).trace = 1) :
    ∃ t, triple m δ t ∧ min 1 (((m:ℝ)*δ)^2) / 972 ≤
      ‖reading m F t - statistic (echoPlusOut (echoTwo m (turn echoPauliZ t)))‖ := by
  obtain ⟨_,_,ht,he⟩ := echoTwo_cutoff hm hd
  obtain ⟨hp,hq⟩ := hf _ echoPauliZ_unitary
  obtain ⟨t,hs,hb⟩ := echoTwoThreePoint hm ht (echoState_test F) (statistic_disk hp hq)
  refine ⟨t,hs,?_⟩
  rw [reading,pauli_z,echoTwo_pureGate_id hm]
  exact le_trans (by linarith only [he]) hb

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.triple_ball
#print axioms QuantumLearning.Reset.Output.triple_error
