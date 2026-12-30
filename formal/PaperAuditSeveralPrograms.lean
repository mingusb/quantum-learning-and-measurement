import PaperAuditSeveralAxes

/-!
# Turning the chosen responses into a single classical lottery over fixed sequences
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p d : ℕ} {B : Procedures (Params p)} {F : Params p → ℝ}

theorem design_all (hn : ∀ v, 0 ≤ F v)
    (hs : ∀ v, ∃ u ∈ attainable B, √(F v) ≤ u v) (hd : 0 < d)
    {z : Fin d → (Params p →L[ℝ] ℝ)} (hz : ∀ i, z i ∈ shell F) :
    ∃ (A : Type) (_ : Fintype A) (L : A → Params p → ℝ),
      Randomized B d A L ∧ StopBridge.Law L ∧
      ∀ v, ∑ i, (z i v)^2 ≤ 8.99 * (d:ℝ) * StopFilter.information (observe v L) := by
  have h (i : Fin d) :
      ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Params p → ℝ) (Z : ι → ℝ),
        Draw B ι Q ∧ StopBridge.Law Q ∧ Reports Q Z (coordinate (slopesOf z) i) 8.99 := by
    rw [along]
    apply finite_program hs (c := 9999/10000) (by norm_num) (by norm_num) (by norm_num)
    intro v
    linarith only [hz i v, hn v]
  choose α f Q Z he hl hw using h
  have hu (i : Fin d) : 0 ≤ uniform d i := by unfold uniform;positivity
  have hy := StopBridge.Law.mix hl hu (uniform_total hd)
  exact ⟨Σ i, α i,inferInstance,_,.choose hd he,hy,rich hy (selected_centered hd hw)
    (by positivity) (selected_bound hw)⟩

#print axioms design_all
end QuantumLearning.Several.Fisher
