import PaperAuditWordPin

/-!
# The two descriptions of the benchmark agree exactly
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperAudit.Output
open QuantumLearning.WordFamily
open QuantumLearning.WordSpectral (operators squareRoot effect_entry)

set_option maxRecDepth 5000
set_option maxHeartbeats 930000

variable {ι Ω : Type} {n : ι → Type} {o d A : Ω → Type}
  {slots : Ω → Finset ι} {S : Stream.Spaces n}
  [Fintype Ω] [∀ i, Fintype (n i)] [DecidableEq ι] [∀ i, DecidableEq (n i)]
  [∀ w, Fintype (A w)] [∀ w, Fintype (o w)] [∀ w, Fintype (d w)]

/-- One can use a record register and measure it in the fixed record basis.
No condition is imposed on the trace of an individual branch. -/
theorem equivalent [∀ w, DecidableEq (A w)]
    (H : ∀ w, A w → Mat (Row n (slots w))) :
    Test slots S H ↔
      ∃ K : Branches n slots A (fun w => Row n (slots w)), Normalized slots S K ∧
        H = induced K (fun _ => pin) := by
  constructor
  · intro h
    obtain ⟨K,hn,hx⟩ := lift h
    refine ⟨K,hn,?_⟩
    funext w y
    apply recover
    intro X
    unfold induced
    rw [move, pin_trace, hx]
  · rintro ⟨K,hn,rfl⟩
    exact read hn (fun _ y => pin_pos y) (fun _ => pin_one)

end QuantumLearning.PaperAudit.Output

#print axioms QuantumLearning.PaperAudit.Output.equivalent
