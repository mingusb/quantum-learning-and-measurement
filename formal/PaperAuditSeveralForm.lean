import PaperAuditSeveralScore

/-!
# One measurement retains the specified fraction along every tangent
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports


variable {p : ℕ} {Ω A : Type} [Fintype Ω] [Fintype A]

lemma projected {V W : Matrix (Fin p) (Fin p) ℝ} {k : ℝ} (hw : W ≤ k • V)
    (v : Params p) : v ⬝ᵥ W *ᵥ v ≤ k * (v ⬝ᵥ V *ᵥ v) := by
  have hp : (k • V-W).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hw)
  have ht := hp.dotProduct_mulVec_nonneg v
  rw [star_trivial,Matrix.sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at ht
  exact sub_nonneg.mp ht

lemma cancel {x y z k : ℝ} (hy : 0 ≤ y) (hk : 0 ≤ k)
    (hx : 0 ≤ x) (he : x^2 ≤ z*y) (hz : z ≤ k*x) : x ≤ k*y := by
  obtain ha|ha := hx.eq_or_lt
  · rw [← ha]
    exact mul_nonneg hk hy
  apply le_of_mul_le_mul_left _ ha
  linarith only [he,mul_le_mul_of_nonneg_right hz hy]

variable (R : StopBridge.Reference (Params p) Ω)
    {Q : A → Params p → ℝ} {Z : Fin p → A → ℝ} {W : Matrix (Fin p) (Fin p) ℝ}

theorem compare (hq : StopBridge.Law Q)
    (hj : Reset.Precision.Joint Q Z 0 (matrix R) W)
    {k : ℝ} (hk : 0 ≤ k) (hw : W ≤ k • matrix R) (v : Params p) :
    StopFilter.information (observe v R.Q) ≤ k * StopFilter.information (observe v Q) := by
  have hh := (hj.centered hq).transform (singleRow v)
  have hu : StopBridge.LawBound Q (fun t => StopFilter.information (observe t Q)) :=
    ⟨hq,fun _ => le_rfl⟩
  have ht := hu.score (hh.response 0) v
  have he : coordinate (singleRow v * matrix R) 0 v = v ⬝ᵥ matrix R *ᵥ v := by
    rw [coordinate_apply,← Matrix.mulVec_mulVec]
    rfl
  rw [he,hh.risk,singleRow_diagonal,direction] at ht
  have hp := projected hw v
  rw [direction] at hp
  rw [R.info_eq]
  exact cancel (hq.smooth v).information_nonneg hk (R.nonnegative v) ht hp

#print axioms projected
#print axioms cancel
#print axioms compare
end QuantumLearning.Several.Fisher
