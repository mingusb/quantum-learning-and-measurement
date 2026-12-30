import ResetBridgeOutputCutOpen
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

def Internal (budget m : ℕ) (cap : ℕ → ℕ) := ∀ j, j+1 < m → cap j ≤ budget

omit [DecidableEq b] in
theorem Layout.internal_runs [ha : Nonempty a] (hr : Layout n b cap R)
    (hb : Internal budget m cap) : Runs n b budget R := by
  revert ha
  induction hr with
  | finish hL => intro; exact .finish hL
  | @step cap a d ω _ _ _ _ _ η _ m L F hd hL hF ih =>
    intro
    obtain ⟨⟨x⟩,hd'⟩ := stage_live hL
    have hm := (hF x).positive
    exact .step (hd.trans (hb 0 (by omega))) hL fun x =>
      ih x fun j hj => hb (j+1) (by omega)

variable [Nonempty a] [DecidableEq ι]

theorem internal_robust [Nonempty ι] (hs : Suitable C H) (u : ι ↪ Fin p)
    (hr : Broad n (a × n × n) cap S) (hb : Internal budget m cap) :
    let P := attach a C
    let W := Probes.directions a C H
    let F := responseAt S (sensor u H)
    let r := evaluation P P (F 0)
    let τ := deficit P W budget
    r ∈ Set.Icc (0 : ℝ) 1 ∧
    ((Fintype.card a * (Fintype.card ι + 1) - budget : ℕ) : ℝ) /
      (2 * Fintype.card a) ≤ τ ∧
    localScore P W u F ≤ (m : ℝ) * Fintype.card ι - 1/2 * ((m : ℝ)-1) * r * τ +
      m * Real.sqrt (2 * (1-r) * Fintype.card ι) := by
  obtain ⟨ω,_,R,hR,rfl⟩ := hr.finite
  exact hs.robust u (hR.internal_runs hb)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Layout.internal_runs
#print axioms QuantumLearning.Reset.Output.internal_robust
