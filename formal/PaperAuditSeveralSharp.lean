import PaperAuditSeveralInspect
import PaperAuditSeveralMaximum

/-!
# The exact universal fraction on a menu of p commuting binary sensors
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

def rates (p : ℕ) : Set ℝ :=
  {c | ∃ (A : Fin p → Type) (_ : ∀ i, Fintype (A i)) (H : ∀ i, A i → Mat (entries i)),
    Test sensors bitSpace H ∧
    ∀ (B : Fin p → Type) [∀ i, Fintype (B i)] (G : ∀ i, B i → Mat (entries i)),
      Test sensors bitSpace G → ∀ v, c * worth G v ≤ worth H v}

/-- A single design works for every direction against a different specialist for each.
The dimensional price is unavoidable even with unrestricted quantum memory. -/
theorem sharp (hp : 0 < p) : IsGreatest (rates p) (1 / (p:ℝ)) := by
  constructor
  · refine ⟨fun _ => Bool,inferInstance,inspect (uniform p),(balanced hp).1,?_⟩
    intro B _ G hg v
    rw [(balanced hp).2 v,one_div,← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply greatest hg
    intro i
    exact Finset.single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rintro c ⟨A,_,H,hh,hc⟩
  obtain ⟨j,hj⟩ := ceiling hp hh
  have hi := (hc _ _ (expert j).1 (axis j)).trans hj
  rw [(expert j).2,show axis j j = 1 by simp [axis],one_pow,mul_one] at hi
  exact hi

#print axioms sharp
end QuantumLearning.Several.Fisher
