import ResetBridgeOutputCut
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

def Spec (cap : ℕ → ℕ) (m : ℕ) (f : (Fin p → ℝ) → Mat n)
    (T : Operation a b) (D : Fin p → Operation a b) :=
  ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m),
    Layout n b cap R ∧ Local f T D (repeatOutput R)

omit [DecidableEq b] in
theorem Spec.sequential {T : Operation a b} (h : Spec cap m f T D)
    (hb : Bounded budget m cap) : Sequential budget m f T D := by
  obtain ⟨ω,_,R,hl,he⟩ := h
  exact ⟨ω,inferInstance,R,hl.runs hb,he⟩

omit [DecidableEq b] in
theorem Sequential.layout [Nonempty a] {T : Operation a b} (h : Sequential budget m f T D)
    (hb : Enough budget m cap) : Spec cap m f T D := by
  obtain ⟨ω,_,R,hr,he⟩ := h
  exact ⟨ω,inferInstance,R,prescribed hr hb,he⟩

def Covers (a n : Type) [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (p m : ℕ) (cap : ℕ → ℕ) : Prop :=
  ∀ (b : Type) [Fintype b] [DecidableEq b] (f : (Fin p → ℝ) → Mat n) (A : Axis p → Mat n)
    (T : Operation a b) (D : Fin p → Operation a b), Sensor f A → CPTP T →
    Joint m f T D → Spec cap m f T D

theorem each_level (a n : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype n] [DecidableEq n] [Nonempty n] (p : ℕ) (hm : 2 ≤ m) :
    Covers a n p m cap ↔ Enough (levels a n p) m cap := by
  constructor
  · intro hc
    obtain ⟨_,_,_,hf,ht,hj,hw⟩ := obstruction a n p hm
    obtain ⟨ω,_,R,hr,hl⟩ := hc _ _ _ _ _ hf ht hj
    exact hr.required (hw ω R _ (hr.runs (bounded _ _)) hl).1
  intro hc _ _ _ _ _ _ _ hf ht hj
  exact ((universal_levels hf (by omega) ht).mp hj).layout hc

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Spec.sequential
#print axioms QuantumLearning.Reset.Output.Sequential.layout
#print axioms QuantumLearning.Reset.Output.each_level
