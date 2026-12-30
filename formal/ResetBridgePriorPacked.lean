import ResetBridgePriorInteractive
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W : Type} [MeasurableSpace W]
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts Finset
variable {p q' : List Port} {F : Ω → Mat (Fin n → history p)}

theorem packed (hf : Joint p F)
    {Y : Ω → Sq p ℂ} (hy : ∀ y, FinitePorts.Physical p (Y y))
    (hs : ∀ X, FinitePorts.Physical p X →
      1/2 + γ ≤ Block.Learn.chance (productLaw F X) (fun y => Forecast p X (Y y) ε))
    (h : Trimming p q') (hg : Packing n h.extend)
    {e : history q' ≃ B × T × A} (hc : Corresponds pre e)
    (hb : 2 ≤ Fintype.card B) (he : 0 < ε)
    (he' : 48 * gain * ε ≤ 1) (hγ : 0 < γ) :
    ((inputDim q' * outputDim q' : ℕ) : ℝ)^2 < factor γ * n * ε^2 := by
  classical
  let g := (packIndex n e).chain hg
  let s := split (T × A) (halves B)
  have ht := hf.independent g (h.hard hc)
  have hl : Confident (tester pre B A) s (jointLaw (measurePacked g hf.1)
      (Registers.wires (Fin n) (B × T × A))) (fun y => arrange e.symm (h.restrict (Y y)))
      ε γ := by
    intro H ha
    rw [hf.law g]
    have hd : Block.Last.Device (s.base H) := valid _ H ha
    have hi := hs _ (h.hard hc _ hd)
    unfold Block.Learn.chance at hi
    refine ⟨_,hi,?_⟩
    intro y hmem
    have hh := (h.hard_iff hc _ hd (hy y)).mp (mem_filter.mp hmem).2
    change pre.dist _ _ / 2 ≤ ε
    linarith only [hh]
  have hm := joint_required hb (ht.regular (Coordinates.canonical _))
    (by positivity) he he' hγ hl
  rw [Fintype.card_fin] at hm
  rw [← Ports.size q', Fintype.card_congr e]
  exact hm

theorem unrestricted (hf : Joint p F)
    (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hn : core p ≠ []) (he : 0 < ε) (he' : 48 * gain * ε ≤ 1) (hγ : 0 < γ)
    {Y : Ω → Sq p ℂ} (hy : ∀ y, FinitePorts.Physical p (Y y))
    (hs : ∀ X, FinitePorts.Physical p X →
      1/2 + γ ≤ Block.Learn.chance (productLaw F X) (fun y => Forecast p X (Y y) ε)) :
    ((inputDim (core p) * outputDim (core p) : ℕ) : ℝ)^2 < factor γ * n * ε^2 := by
  obtain ⟨a,q,hq,hb⟩ := (core_head ho).resolve_left hn
  have hu := packed_trim p hi ho
  rw [hq] at hu ⊢
  obtain ⟨h,_,hg⟩ := hu
  obtain ⟨g⟩ := hg n
  have hi' : Fintype.card a.input * inputDim q ≠ 0 := h.coreIn
  have ho' : Fintype.card a.output * outputDim q ≠ 0 := h.coreOut
  have : Nonempty a.input :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hi').1)
  have : Nonempty a.output := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T,_,_,_,pre,e,hp⟩ := earlier q
    (mul_ne_zero_iff.mp hi').2 (mul_ne_zero_iff.mp ho').2
  exact packed hf hy hs h g (hp.last_corresponds h.coreIn h.coreOut) hb he he' hγ

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.packed
#print axioms QuantumLearning.Reset.CosinePrior.unrestricted
