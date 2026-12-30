import ResetBridgeOutputNeighborhood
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
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable {S : Schedule n a (a × n × n) m}

theorem stable_levels (a n : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype n] [DecidableEq n] [Nonempty n] (p : ℕ) (hm : 2 ≤ m) :
    ∃ (f : (Fin p → ℝ) → Mat n) (A : Axis p → Mat n)
      (T : Operation a (a × n × n)) (D : Fin p → Operation a (a × n × n))
      (V : Set (Jet a (a × n × n) (Fin p))),
      Sensor f A ∧ CPTP T ∧ Joint m f T D ∧ IsOpen V ∧ coordinates T D ∈ V ∧
      ∀ (cap : ℕ → ℕ) (G : Operation a (a × n × n)) (E : Fin p → Operation a (a × n × n)),
        Physical cap m f G E → coordinates G E ∈ V →
        ∀ j, j+1 < m → Fintype.card a * min (p+1) (Fintype.card n ^ 2) ≤ cap j := by
  obtain ⟨C,H,hs,hf,ht,hj,_⟩ := obstruction a n p hm
  obtain ⟨V,hv,he,hb⟩ := open_cuts hs (indices n p) a m
  refine ⟨_,_,_,_,chooseJet (indices n p) ⁻¹' V,hf,ht,hj,
    hv.preimage (choose_continuous _),?_,?_⟩
  · rw [Set.mem_preimage,target_jet]
    exact he
  rintro cap G E ⟨S,hS,hL⟩ hV
  rw [Set.mem_preimage,← response_jet hL] at hV
  have hu := hb cap S hS hV
  rw [show Fintype.card (Fin (active n p)) + 1 = min (p+1) (Fintype.card n ^ 2) by
    have hp : 0 < Fintype.card n ^ 2 := pow_pos Fintype.card_pos _
    rw [Fintype.card_fin,active]
    omega] at hu
  exact hu

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.stable_levels
