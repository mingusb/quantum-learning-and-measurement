import PaperAuditSeveralExchange

/-!
# Select response directions inside their actual span
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

open Reset.Reuse.Design

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E}

omit [FiniteDimensional ℝ E] in
lemma separates {d : ℕ} (g : (Submodule.span ℝ K) ≃ₗ[ℝ] (Fin d → ℝ)) :
    Separating (g '' ((↑) ⁻¹' K)) := by
  intro H h
  have hz (x : E) (hx : x ∈ Submodule.span ℝ K) :
      g ⟨x,hx⟩ ⬝ᵥ H = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact h _ ⟨_,hx,rfl⟩
    | zero =>
      change g 0 ⬝ᵥ H = 0
      rw [map_zero,zero_dotProduct]
    | add x y hx hy ix iy =>
      change g (⟨x,hx⟩ + ⟨y,hy⟩) ⬝ᵥ H = 0
      rw [map_add,add_dotProduct,ix,iy,zero_add]
    | smul a x hx ix =>
      change g (a • ⟨x,hx⟩) ⬝ᵥ H = 0
      rw [map_smul,smul_dotProduct,ix,smul_zero]
  have ht := hz _ (g.symm H).property
  rw [Subtype.coe_eta,g.apply_symm_apply] at ht
  exact dotProduct_self_eq_zero.mp ht

theorem restricted (hc : IsCompact K) :
    IsCompact ((↑) ⁻¹' K : Set (Submodule.span ℝ K)) :=
  (Submodule.span ℝ K).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage hc

#print axioms separates
#print axioms restricted
end QuantumLearning.Several.Fisher
