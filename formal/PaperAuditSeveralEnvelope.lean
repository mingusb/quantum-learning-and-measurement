import PaperAuditSeveralAxes

/-!
# The same compact body bounds every competitor and every direction
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ} {Ω : Type} [Fintype Ω] {F : Params p → ℝ}

lemma at_most_parameters (F : Params p → ℝ) : dimension (shell F) ≤ p := by
  have h := (Submodule.span ℝ (shell F)).finrank_le
  rw [dual_dimension,Module.finrank_pi,Fintype.card_fin] at h
  exact h

lemma touches (R : StopBridge.Reference (Params p) Ω)
    (hb : LawBound R.Q (fun v => 8.982 * F v)) (v : Params p) :
    ∃ g ∈ shell F, StopFilter.information (observe v R.Q) = (g v)^2 := by
  let g := R.gradient (R.normalized v)
  refine ⟨g,?_,?_⟩
  · have hs := rescale_report (g := g) R.law (b := 1) (by norm_num)
      (R.moments (R.normalized_mem v)) (by rw [Real.sqrt_one,one_smul])
    obtain ⟨_,hc,hw⟩ := hs.restore R.law 0
    intro u
    have hn := (R.law.smooth u).information_nonneg.trans (hb.info u)
    exact (hb.score hc u).trans (mul_le_of_le_one_left hn hw)
  · rw [R.info_eq,show g v = _ from R.supported v,Real.sq_sqrt (R.nonnegative v)]

lemma flat (h0 : dimension (shell F) = 0) (g : Params p →L[ℝ] ℝ) (hg : g ∈ shell F) :
    g = 0 := by
  have ht : g ∈ Submodule.span ℝ (shell F) := Submodule.subset_span hg
  rw [Submodule.finrank_eq_zero.mp h0] at ht
  exact ht

#print axioms at_most_parameters
#print axioms touches
#print axioms flat
end QuantumLearning.Several.Fisher
