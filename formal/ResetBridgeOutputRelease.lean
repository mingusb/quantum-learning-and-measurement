import ResetBridgeOutputDriven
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
variable {F : Mat n → Matrix d a ℂ} {R : Paths n a b ω m}

theorem driven_layout [Nonempty n] [Nonempty a]
    {F : Mat n → Matrix (b × h) a ℂ} (hF : Driven n a m F) (hm : 0 < m) :
    ∃ (z : ℕ) (S : Schedule n a b m),
      Flexible n b (fun _ => z) S ∧ sameGate S = fun V => Radius.reduced (F V) := by
  obtain ⟨z,ω,_,R,hr,he⟩ := driven_release hF hm (channelOmit_complete (b := b) (e := h))
  refine ⟨z,result R,hr.broad.flexible,funext fun V => ?_⟩
  rw [sameGate,result,← picture_apply,← picture_cross]
  congr 1
  apply LinearMap.ext
  intro X
  exact (he V X).trans (omission _)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.driven_layout
