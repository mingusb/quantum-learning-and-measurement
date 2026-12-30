import PaperAuditProcessAll
import PaperAuditMQuotaTails

/-!
# A strict gap on one device yields a sharp threshold on lists
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

open PaperAudit.Quota
variable [DecidableEq L] {A F : L → Mat D} {p q : ℝ}

omit [DecidableEq L] in
lemma score_nonneg (ha : source V A) (hf : test V F) : 0 ≤ score A F :=
  sum_nonneg fun j _ => rp_nonneg (ha.1 j) (hf.1 j)

/-- The fixed circuit has exponentially small failure probability above its own error fraction. -/
theorem above (ha : source V A) (hf : test V F) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (h : 1-score A F < q) (n : ℕ) :
    1 - pass A (copies (n:=n) F) ⌊(n:ℝ)*q⌋₊ ≤ tailBase q (1-score A F) ^ n := by
  have he : (1-score A F) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (score_le ha hf), sub_le_self _ (score_nonneg ha hf)⟩
  rw [pass,copies_cdf ha hf]
  exact upper_tail_le he hq h n

variable [Nonempty D] [Nonempty L]

/-- Even fully correlated guesses pass exponentially rarely below the best single-device error. -/
theorem below (hv : traceless V) (ha : source V A)
    (hu : p ∈ upperBounds (values V A)) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (h : q < 1-p)
    {n : ℕ} {H : Sheet D L n} (hh : valid V H) :
    pass A H ⌊(n:ℝ)*q⌋₊ ≤ tailBase q (1-p) ^ n :=
  lower_tail_le ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩ hq h n _
    (fun v ht => quota_discount hv ha hh hu _ v ⟨ht.1.le,ht.2⟩)

/-- A strict advantage on one instrument suffices. The two sets of permitted
normalizations may be different. No equality of the respective optimizers
is assumed. The stronger test is used separately on each device. -/
theorem amplify {W : Submodule ℝ (Mat D)} (hv : traceless V) (ha : source V A)
    (hw : source W A) (hf : test W F) (hu : p ∈ upperBounds (values V A))
    (h : p < score A F) :
    ∃ q ∈ Set.Ioo (0:ℝ) 1, ∃ b ∈ Set.Ioo (0:ℝ) 1, ∀ n : ℕ,
      valid W (copies (n:=n) F) ∧
      1-pass A (copies (n:=n) F) ⌊(n:ℝ)*q⌋₊ ≤ b^n ∧
      ∀ H : Sheet D L n, valid V H → pass A H ⌊(n:ℝ)*q⌋₊ ≤ b^n := by
  have hp := lt_of_lt_of_le (by positivity : 0 < (Fintype.card L : ℝ)⁻¹) (hu (guessing hv ha))
  have h₁ := score_le hw hf
  let q := 1-(p + score A F)/2
  have hq : q ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> unfold q <;> linarith
  have hl : 1-score A F < q := by unfold q; linarith
  have hr : q < 1-p := by unfold q; linarith
  have he : tailBase q (1-score A F) = tailBase q (1-p) := by
    unfold tailBase q
    congr 1
    ring
  refine ⟨q,hq,_,tailBase_mem hr.ne,fun n => ⟨separate hf n,?_,?_⟩⟩
  · simpa only [he] using above hw hf ⟨hq.1.le,hq.2.le⟩ hl n
  · exact fun _ hh => below hv ha hu ⟨hp.le,h.le.trans h₁⟩ ⟨hq.1.le,hq.2.le⟩ hr hh

#print axioms score_nonneg
#print axioms above
#print axioms below
#print axioms amplify
end QuantumLearning.ProcessReading
