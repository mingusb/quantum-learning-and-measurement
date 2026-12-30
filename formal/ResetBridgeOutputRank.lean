import ResetBridgeOutputDelivery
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

theorem compression [Nonempty a] (hf : Sensor f A) (hm : 0 < m)
    (hn : Nᴴ * N = 1) (hp : Test m A N D Φ Y) :
    LabelFree m f A N D Y (Fin (bundle Y).rank) (n × a) ∧
    (bundle Y).rank ≤ Fintype.card a * finrank ℂ (directions A) ∧
    Fintype.card a * finrank ℂ (directions A) ≤ Probes.levels a n p ∧
    ∀ budget ≥ (bundle Y).rank, Sequential budget m f (Operations.cross N N) D := by
  obtain ⟨hl,hu,hv⟩ := (test_iff_program.mp hp).implementation hf hm hn
  exact ⟨hl,hu,hv,fun _ hb => no_feedback hf hm hl (by rw [Fintype.card_fin]; exact hb)⟩

theorem universal_levels [Nonempty a] (hf : Sensor f A) (hm : 0 < m)
    {T : Operation a b} (ht : CPTP T) :
    Joint m f T D ↔ Sequential (Probes.levels a n p) m f T D := by
  refine ⟨?_,Sequential.joint⟩
  intro hj
  obtain ⟨N,hn,ht',he,h⟩ := feasibility hf hm ht D
  obtain ⟨Φ,Y,hp⟩ := h.mp hj
  obtain ⟨_,h₁,h₂,hs⟩ := compression hf hm hn (test_iff_program.mpr hp)
  rw [he]
  exact hs _ (h₁.trans h₂)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.compression
#print axioms QuantumLearning.Reset.Output.universal_levels
