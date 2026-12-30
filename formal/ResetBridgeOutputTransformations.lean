import ResetBridgeOutputActionSensor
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
variable {g : (Fin p → ℝ) → Mat a} {B : Axis p → Mat a}
  {H : Fin p → Mat n} {G : Fin p → Mat a} {U : Mat n} {V : Mat a}
open Operations.Queries

def queries (f g : (Fin p → ℝ) → Mat n) : Set ℕ :=
  {m | Gate (fun _ => Fintype.card n) m f g}

theorem queries_iff [Nonempty n] {g : (Fin p → ℝ) → Mat n} {B : Axis p → Mat n}
    (hf : Sensor f A) (hg : Sensor g B) :
    m ∈ queries f g ↔ 0 < m ∧ m ∈ gateCounts f g := by
  change Gate _ _ _ _ ↔ _
  rw [gate_counts_iff hg]
  constructor
  · intro h
    obtain ⟨_,_,_,hr,_⟩ := (show Gate _ _ _ _ from h)
    exact ⟨hr.positive,((gate_physical hg).mp h).joint⟩
  rintro ⟨hm,h⟩
  exact (gate_test hf hg hm).mpr ⟨(gate_joint hf hg hm).mp h,fun _ _ => le_rfl⟩

theorem query_least [Nonempty n] {g : (Fin p → ℝ) → Mat n} {B : Axis p → Mat n}
    (hf : Sensor f A) (hg : Sensor g B) (hm : 0 < m) (h : IsLeast (gateCounts f g) m) :
    IsLeast (queries f g) m :=
  ⟨(queries_iff hf hg).mpr ⟨hm,h.1⟩,fun _ hk => h.2 ((queries_iff hf hg).mp hk).2⟩

theorem transformations [Nonempty n] (hf : Full H) (hs : Sensor f (tangent H))
    (hn : 2 ≤ Fintype.card n) :
    IsLeast (queries f (fun θ => (f θ)ᴴ)) (Fintype.card n ^ 2 - 1) ∧
    IsLeast (queries f (fun θ => (f θ)ᵀ)) (Fintype.card n + 1) ∧
    IsLeast (queries f (fun θ => (f θ).map star)) (Fintype.card n - 1) := by
  obtain ⟨hi,ht,hc⟩ := hf.least hs hn
  have hz : 4 ≤ Fintype.card n ^ 2 := by nlinarith
  exact ⟨query_least hs (adjoint_sensor hs) (by omega) hi,
    query_least hs (transpose_sensor hs) (by omega) ht,
    query_least hs (conjugate_sensor hs) (by omega) hc⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.queries_iff
#print axioms QuantumLearning.Reset.Output.query_least
#print axioms QuantumLearning.Reset.Output.transformations
