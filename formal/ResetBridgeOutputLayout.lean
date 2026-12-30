import ResetBridgeOutputUnitary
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

def next (cap : ℕ → ℕ) (j : ℕ) := cap (j + 1)

inductive Layout (n b : Type) [Fintype n] [DecidableEq n] [Fintype b] :
    (cap : ℕ → ℕ) → {a ω : Type} → [Fintype a] → [DecidableEq a] → [Fintype ω] → {m : ℕ} →
      Paths n a b ω m → Prop where
  | finish {cap : ℕ → ℕ} {a ω : Type} [Fintype a] [DecidableEq a] [Fintype ω]
      {L : Action n a b ω} (hL : Stage L) : Layout n b cap (last L)
  | step {cap : ℕ → ℕ} {a d ω : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
      [Fintype ω] {η : ω → Type} [∀ x, Fintype (η x)] {m : ℕ}
      {L : Action n a d ω} {R : ∀ x, Paths n d b (η x) m}
      (hd : Fintype.card d ≤ cap 0) (hL : Stage L)
      (hR : ∀ x, Layout n b (next cap) (R x)) :
      Layout n b cap (prepend L R)

def Enough (budget m : ℕ) (cap : ℕ → ℕ) := ∀ j, j + 1 < m → budget ≤ cap j

def Bounded (budget m : ℕ) (cap : ℕ → ℕ) := ∀ j, j < m → cap j ≤ budget

omit [DecidableEq b] in
theorem Layout.positive (hl : Layout n b cap R) : 0 < m := by
  cases hl <;> exact Nat.succ_pos _

omit [DecidableEq b] in
theorem Layout.runs (hl : Layout n b cap R) (hb : Bounded budget m cap) :
    Runs n b budget R := by
  induction hl with
  | finish hL => exact .finish hL
  | @step cap a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    exact .step (hd.trans (hb 0 (by omega))) hL fun x => ih x fun j hj =>
      hb (j+1) (by omega)

omit [DecidableEq b] in
theorem stage_live [Nonempty a] {L : Action n a b ω} (hl : Stage L) :
    Nonempty ω ∧ Nonempty b := by
  obtain ⟨i⟩ := (inferInstance : Nonempty a)
  have he := Matrix.ext_iff.mpr hl.nominal i i
  constructor
  · by_contra h
    let _ : IsEmpty ω := not_nonempty_iff.mp h
    simp at he
  by_contra h
  let _ : IsEmpty b := not_nonempty_iff.mp h
  simp [Matrix.sum_apply,Matrix.mul_apply] at he

omit [DecidableEq b] in
theorem prescribed [hne : Nonempty a] (hr : Runs n b budget R) (hb : Enough budget m cap) :
    Layout n b cap R := by
  revert hne
  induction hr generalizing cap with
  | finish hL => intro; exact .finish hL
  | @step a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    intro hne
    obtain ⟨⟨i⟩,hd'⟩ := stage_live hL
    have hm := (hR i).positive
    exact .step (hd.trans (hb 0 (by omega))) hL fun x => ih x (fun j hj =>
      hb (j+1) (by omega))

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Layout.positive
#print axioms QuantumLearning.Reset.Output.Layout.runs

#print axioms QuantumLearning.Reset.Output.prescribed
