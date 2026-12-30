import ResetBridgeOutputGatePhysical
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

theorem gate_test [Nonempty a] (hf : Sensor f A) (hg : Sensor g B) (hm : 0 < m) :
    Gate cap m f g ↔ Transforms m (generator A) (generator B) ∧
      Enough (Fintype.card a) m cap := by
  rw [recenter hf hg,gate_physical (center_sensor hg)]
  obtain ⟨hz,hd⟩ := normalized_gate (center_sensor hg) (generator_hermitian hg)
  rw [hz,hd]
  exact unitary_cut (center_sensor hf) hm (generator_hermitian hf) (generator_hermitian hg)

theorem gate_feedback [Nonempty a] [Nonempty n]
    (hf : Sensor f A) (hg : Sensor g B) (hm : 0 < m) :
    (∃ S : Schedule n a a m, Flexible n a cap S ∧
      Local f (gateOp (g 0)) (gateDelta B) (fun V => S (fun _ => V))) ↔
      Transforms m (generator A) (generator B) ∧ Enough (Fintype.card a) m cap := by
  rw [record_iff,← gate_physical hg,gate_test hf hg hm]

theorem gate_joint [Nonempty a] (hf : Sensor f A) (hg : Sensor g B) (hm : 0 < m) :
    Joint m f (gateOp (g 0)) (gateDelta B) ↔ Transforms m (generator A) (generator B) := by
  constructor
  · intro h
    let cap := fun _ : ℕ => Probes.levels a n p
    have he : Enough (Probes.levels a n p) m cap := fun _ _ => le_rfl
    have hs := ((universal_levels hf hm (gate_cptp (hg.unitary 0))).mp h).layout he
    exact ((gate_test hf hg hm).mp ((gate_physical hg).mpr (physical_iff.mpr hs))).1
  intro h
  have he : Enough (Fintype.card a) m (fun _ => Fintype.card a) := fun _ _ => le_rfl
  exact ((gate_physical hg).mp ((gate_test hf hg hm).mpr ⟨h,he⟩)).joint

theorem gate_least [Nonempty a] (hf : Sensor f A) (hg : Sensor g B) (hm : 2 ≤ m)
    (ht : Joint m f (gateOp (g 0)) (gateDelta B)) :
    IsLeast {k | Gate (fun _ => k) m f g} (Fintype.card a) := by
  have hp : 0 < m := by omega
  exact ⟨(gate_test hf hg hp).mpr ⟨(gate_joint hf hg hp).mp ht,fun _ _ => le_rfl⟩,
    fun _ h => ((gate_test hf hg hp).mp h).2 0 hm⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.gate_test
#print axioms QuantumLearning.Reset.Output.gate_feedback
#print axioms QuantumLearning.Reset.Output.gate_joint
#print axioms QuantumLearning.Reset.Output.gate_least
