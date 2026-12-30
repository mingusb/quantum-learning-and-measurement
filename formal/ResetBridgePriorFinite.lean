import ResetBridgePriorMinimax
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
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts
variable {p q' : List Port} {e : history p ≃ B × T × A} {η : ℝ}

theorem finite (p : List Port) (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hr : 0 < r) (he : 0 < ε) (he' : 48 * gain * ε < 1) (hη : 0 < η) (hη' : η < 1/2) :
    (core p = [] ∧ ∀ Z, FinitePorts.Physical p Z ↔ Z = 1) ∨
    ∃ (a : Port) (q : List Port) (h : Trimming p (a :: q))
      (T : Type) (_ : Fintype T) (_ : DecidableEq T) (_ : Nonempty T)
      (pre : Earlier T) (e : history q ≃ T) (_ : Nonempty a.input),
      core p = a :: q ∧ Literal h ∧ 2 ≤ Fintype.card a.output ∧
      Prefix pre e ∧ Corresponds pre (last a e) ∧
      h.design r ε η ⊆ h.network pre (last a e) r ε η ∧
      ∀ S : Set ℕ, h.design r ε η ⊆ S → S ⊆ h.network pre (last a e) r ε η →
        Sharp S (core p) r ε η := by
  rcases core_head ho with hc | ⟨a,q,hc,hb⟩
  · exact Or.inl ⟨hc, fun _ => no_output hi ho hc⟩
  right
  have ht := literal_trim p hi ho
  rw [hc] at ht
  obtain ⟨h,hl⟩ := ht
  have hi' : Fintype.card a.input * inputDim q ≠ 0 := h.coreIn
  have ho' : Fintype.card a.output * outputDim q ≠ 0 := h.coreOut
  have : Nonempty a.input :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hi').1)
  have : Nonempty a.output := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T,_,_,_,pre,e,hp⟩ := earlier q
    (mul_ne_zero_iff.mp hi').2 (mul_ne_zero_iff.mp ho').2
  have hv := hp.last_corresponds h.coreIn h.coreOut
  refine ⟨a,q,h,T,inferInstance,inferInstance,inferInstance,pre,e,inferInstance,
    hc,hl,hb,hp,hv,?_,?_⟩
  · rw [h.design_eq,h.network_eq hv]
    exact hv.allowed h.coreIn h.coreOut
  · intro S h₁ h₂
    rw [h.design_eq] at h₁
    rw [h.network_eq hv] at h₂
    rw [hc]
    exact minimax hv h.coreIn h.coreOut hb hr he he' hη hη' h₁ h₂

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.finite
