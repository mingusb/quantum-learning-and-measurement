import ResetBridgeOutputLeast
import StopBridgeNominal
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

variable {H : Fin p → Mat n} {G : Fin p → Mat a}

theorem unitary_joint [Nonempty a] (hf : Sensor f (tangent H)) (hm : 0 < m)
    (hh : ∀ i, (H i).IsHermitian) (hg : ∀ i, (G i).IsHermitian) :
    Joint m f LinearMap.id (shifts G) ↔ Transforms m H G :=
  (joint_iff _).trans (unitary_iff hf hm hh hg)

theorem unitary_design [Nonempty a] (hf : Sensor f (tangent H)) (hm : 0 < m)
    (hh : ∀ i, (H i).IsHermitian) (hg : ∀ i, (G i).IsHermitian)
    (hb : Fintype.card a ≤ budget) :
    Sequential budget m f LinearMap.id (shifts G) ↔ Transforms m H G := by
  refine ⟨fun h => (unitary_joint hf hm hh hg).mp h.joint,?_⟩
  intro ht
  obtain ⟨Φ,_,hl⟩ := ht.implementation hf hm hh hg
  rw [← fixed_cross]
  exact no_feedback hf hm hl hb

theorem identity_lower [Nonempty a] (hf : f 0 = 1) {D : Fin p → Operation a a}
    (hs : Sequential budget m f LinearMap.id D) (hm : 2 ≤ m) :
    Fintype.card a ≤ budget := by
  obtain ⟨ω,_,R,hr,hl⟩ := hs
  have hh := hl.1
  rw [hf,repeatOutput,← picture_apply] at hh
  have he := picture_injective hh
  exact identity_register hr ⟨0,by omega⟩ hm (fun X => LinearMap.congr_fun he X)

theorem unitary_least [Nonempty a] (hf : Sensor f (tangent H)) (hm : 2 ≤ m)
    (hh : ∀ i, (H i).IsHermitian) (hg : ∀ i, (G i).IsHermitian)
    (ht : Joint m f LinearMap.id (shifts G)) :
    IsLeast {k | Sequential k m f LinearMap.id (shifts G)} (Fintype.card a) := by
  have hp : 0 < m := by omega
  exact ⟨(unitary_design hf hp hh hg le_rfl).mpr ((unitary_joint hf hp hh hg).mp ht),
    fun _ hb => identity_lower hf.nominal hb hm⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.unitary_joint
#print axioms QuantumLearning.Reset.Output.unitary_design
#print axioms QuantumLearning.Reset.Output.identity_lower
#print axioms QuantumLearning.Reset.Output.unitary_least
