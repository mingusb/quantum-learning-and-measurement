import ResetBridgeOutputLocal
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

def Joint (m : ℕ) (f : (Fin p → ℝ) → Mat n) (R : Operation a b) (D : Fin p → Operation a b) :=
  ∃ F : Operation (Slots m n) (b × a),
    Radius.Slot.Experiment F ∧ Local f R D (Radius.Slot.original F)

def unfoldTest (K : Matrix (b × h) (Slots m n × a) ℂ) (i : h) :
    Matrix (b × a) (Slots m n) ℂ :=
  Matrix.of fun z u => K (z.1,i) (u,z.2)

omit [Fintype n] [Fintype a] [Fintype b] [Fintype h]
  [DecidableEq n] [DecidableEq a] [DecidableEq b] [DecidableEq h] in
theorem foldTest (K : Matrix (b × h) (Slots m n × a) ℂ) :
    Radius.Slot.memory (unfoldTest K) = K := rfl

omit [DecidableEq h] in
theorem slot_of_test (hk : ChannelTest K) :
    Radius.Slot.Experiment (Radius.Slot.applyK (unfoldTest K)) ∧
    Radius.Slot.original (Radius.Slot.applyK (unfoldTest K)) = Radius.output K :=
  ⟨(Radius.Slot.test_iff (unfoldTest K)).mp hk,funext fun V =>
    (Radius.Slot.memory_output (unfoldTest K) V).symm⟩

theorem joint_iff (R : Operation a b) :
    Joint m f R D ↔ Requests m f R D := by
  constructor
  · rintro ⟨F,hf,hl⟩
    obtain ⟨ι,_,K,hk,he⟩ := hf.as_test
    rw [← he,test_local] at hl
    exact ⟨ι,inferInstance,K,hk,hl⟩
  rintro ⟨ι,_,K,hk,ht⟩
  obtain ⟨hs,he⟩ := slot_of_test hk
  exact ⟨_,hs,he.symm ▸ (test_local R).mpr ht⟩

theorem feasibility [Nonempty a] (hf : Sensor f A) (hm : 0 < m)
    {R : Operation a b} (hc : CPTP R) (D : Fin p → Operation a b) :
    ∃ N : Matrix (b × Fin (choi R).rank) a ℂ, Nᴴ*N = 1 ∧ Minimal N ∧
      R = Operations.cross N N ∧ (Joint m f R D ↔ Operations.Admissible m A N D) := by
  obtain ⟨N,hn,hmin,hr,he⟩ := requests_iff hf hm hc D
  exact ⟨N,hn,hmin,hr,(joint_iff _).trans he⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.slot_of_test
#print axioms QuantumLearning.Reset.Output.joint_iff
#print axioms QuantumLearning.Reset.Output.feasibility
