import ResetBridgeOutputUniformStep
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

open EchoMemory.Probes

theorem physical_iff [Nonempty a] {T : Operation a b} :
    Physical cap m f T D ↔ Spec cap m f T D := by
  refine ⟨Physical.finite,?_⟩
  rintro ⟨ω,_,R,hr,he⟩
  exact ⟨_,hr.broad,he⟩

theorem physical_gram [Nonempty a] (hf : Sensor f A) (hm : 0 < m)
    (hn : Nᴴ*N = 1) (ht : Minimal N) (hb : Enough (levels a n p) m cap) :
    Physical cap m f (Operations.cross N N) D ↔ ∃ Φ Y, Test m A N D Φ Y := by
  rw [← gram hf hm hn ht]
  exact ⟨Physical.joint,fun h =>
    physical_iff.mpr (((universal_levels hf hm (channel hn)).mp h).layout hb)⟩

theorem minimal_design [Nonempty a] (hf : Sensor f A) (hm : 0 < m)
    (hn : Nᴴ * N = 1) (hp : Test m A N D Φ Y)
    (hb : Enough (bundle Y).rank m cap) : Physical cap m f (Operations.cross N N) D :=
  physical_iff.mpr (((compression hf hm hn hp).2.2.2 _ le_rfl).layout hb)

theorem each_cut (a n : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype n] [DecidableEq n] [Nonempty n] (p : ℕ) (hm : 2 ≤ m) :
    (∀ (b : Type) [Fintype b] [DecidableEq b] (f : (Fin p → ℝ) → Mat n) (A : Axis p → Mat n)
      (T : Operation a b) (D : Fin p → Operation a b), Sensor f A → CPTP T →
        Joint m f T D → Physical cap m f T D) ↔
        ∀ j, j + 1 < m → Fintype.card a * min (p+1) (Fintype.card n ^ 2) ≤ cap j := by
  simp only [physical_iff]
  exact each_level a n p hm

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.physical_iff
#print axioms QuantumLearning.Reset.Output.physical_gram
#print axioms QuantumLearning.Reset.Output.minimal_design
#print axioms QuantumLearning.Reset.Output.each_cut
