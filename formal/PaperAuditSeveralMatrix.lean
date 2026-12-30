import PaperAuditSeveralMixture

/-!
# A single Loewner inequality between the two Fisher matrices
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports


variable {p : ℕ} {A B : Type} [Fintype A] [Fintype B]

lemma nonnegative (R : StopBridge.Reference (Params p) A) :
    (matrix R).PosSemidef :=
  ((score_joint R).centered R.law).positive R.law

theorem matrix_bound (R : StopBridge.Reference (Params p) A)
    (T : StopBridge.Reference (Params p) B) {k : ℝ} (hk : 0 ≤ k)
    (hc : ∀ v, StopFilter.information (observe v R.Q) ≤ k * StopFilter.information (observe v T.Q)) :
    matrix R ≤ k • matrix T := by
  rw [Matrix.le_iff]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact ((nonnegative T).smul hk).isHermitian.sub (nonnegative R).isHermitian
  intro v
  rw [star_trivial,Matrix.sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    direction,direction]
  have hv := hc v
  rw [R.info_eq,T.info_eq] at hv
  exact sub_nonneg.mpr hv

lemma represented {Q : A → Params p → ℝ} (h : LinearResponse Q) (hl : StopBridge.Law Q) :
    ∃ T : StopBridge.Reference (Params p) A, T.Q = Q := by
  unfold LinearResponse at h
  choose D hd using h
  exact ⟨⟨Q,D,hl,hd⟩,rfl⟩

#print axioms nonnegative
#print axioms matrix_bound
#print axioms represented
end QuantumLearning.Several.Fisher
