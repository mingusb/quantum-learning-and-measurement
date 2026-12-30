import ResetBridgeOutputDirectDilation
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
variable {W : Matrix b (Slots m n × a) ℂ}
  {L : Matrix (n × r) a ℂ} {J : Matrix (b × Fin m) (n × r) ℂ}

def pinned (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (x : Ket a) :=
  channelPin (superpose (channelBranch W U)) x

omit [DecidableEq b] [Fintype b] in
theorem pinned_action (W : Matrix b (Slots m n × a) ℂ) (U Z : Mat n) (x : Ket a) :
    act (coherent W U Z) x = WithLp.toLp 2 (pinned W U x *ᵥ choiKet Z) := by
  rw [pinned,← channelEmbed_act,superpose_mul]
  have h : insertion W U Z = fun i => channelBranch W U i * channelEmbed Z :=
    funext (probes_insertion W U Z)
  rw [coherent,h]

omit [DecidableEq b] in
theorem pinned_gram (ht : ChannelTest W) (hm : 0 < m) (hu : Uᴴ * U = 1)
    (x : Ket a) :
    ∃ G : Mat n, (pinned W U x)ᴴ * pinned W U x = CombFactor.carry n G := by
  obtain ⟨R,_,he⟩ := ht.gram hm hu
  let G : Mat n := Matrix.of fun i j =>
    star x.ofLp ⬝ᵥ ((R.submatrix (fun t => (i,t)) (fun t => (j,t))) *ᵥ x.ofLp)
  refine ⟨G,?_⟩
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [pinned,channelPin_gram,superpose_gram,← channelGram,he]
  by_cases h : i = k <;> simp [CombFactor.carry,h,G,channelFiber,
    Matrix.mulVec,dotProduct]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.pinned_action
#print axioms QuantumLearning.Reset.Output.pinned_gram
