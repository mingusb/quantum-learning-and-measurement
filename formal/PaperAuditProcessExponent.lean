import PaperAuditProcessAll
import PaperAuditMExponentSupremum

/-!
# The exact quota exponent for all finite process instruments
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

open PaperAudit.Quota Filter Topology
variable [DecidableEq L] {A F : L → Mat D} {q : ℝ}

def successes (V : Submodule ℝ (Mat D)) (A : L → Mat D) (q : ℝ)
    (n : ℕ) : Set ℝ :=
  {x | ∃ H : Sheet D L n, valid V H ∧ x = pass A H ⌊(n:ℝ)*q⌋₊}

variable [Nonempty D] [Nonempty L]

/-- The error exponent of the best joint measurement agrees with the
one fixed local design for every strictly subcritical proportion. -/
theorem exponents (hv : traceless V) (ha : source V A) (hf : test V F)
    (hp : 0 < score A F) (hu : score A F ∈ upperBounds (values V A))
    (hq : q ∈ Set.Ico (0:ℝ) (1-score A F)) :
    Tendsto (fun n : ℕ => -Real.log (pass A (copies (n:=n) F) ⌊(n:ℝ)*q⌋₊) / n)
        atTop (𝓝 (binaryDivergence q (1-score A F))) ∧
      Tendsto (fun n : ℕ => -Real.log (sSup (successes V A q n)) / n)
        atTop (𝓝 (binaryDivergence q (1-score A F))) := by
  have he : 1-score A F ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨hq.1.trans_lt hq.2,sub_lt_self _ hp⟩
  constructor
  · exact floor_exponent (P := fun n => pass A (copies (n:=n) F) ⌊(n:ℝ)*q⌋₊) he hq
      (fun _ _ _ hj => copies_ge_mass ha hf hj)
      (fun n v ht => quota_discount hv ha (separate hf n) hu _ v ⟨ht.1.le,ht.2⟩)
  · refine supremum_exponent he hq ?_ ?_
    · intro n j _ hj
      exact ⟨_,⟨copies F,separate hf n,rfl⟩,copies_ge_mass ha hf hj⟩
    · rintro n _ ⟨H,hH,rfl⟩ v ht
      exact quota_discount hv ha hH hu _ v ⟨ht.1.le,ht.2⟩

#print axioms exponents
end QuantumLearning.ProcessReading
