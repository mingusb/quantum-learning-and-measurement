import PaperAuditWordDual

/-!
# Completely positive outputs for a family of experiments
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

abbrev Branches (n : ι → Type) (slots : Ω → Finset ι) (o d : Ω → Type) :=
  ∀ w, d w → Matrix (o w) (Row n (slots w)) ℂ

/-- Trace is normalized only after summing over words. -/
def Normalized (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (K : Branches n slots o d) : Prop :=
  ∀ Y : ∀ i, Mat (n i), (∀ i, proc (S i) (Y i)) →
    ∑ w, (operators (K w) (Stream.tensor (onWord (slots w) Y))).trace = 1

def induced (K : Branches n slots o d) (M : ∀ w, A w → Mat (o w))
    (w : Ω) (y : A w) : Mat (Row n (slots w)) :=
  effect (K w) (M w y)

variable {K : Branches n slots o d} {M : ∀ w, A w → Mat (o w)}

theorem read [∀ w, DecidableEq (o w)] (h : Normalized slots S K)
    (hp : ∀ w y, (M w y).PosSemidef) (ht : ∀ w, ∑ y, M w y = 1) :
    Test slots S (induced K M) := by
  refine ⟨fun w y => positive _ (hp w y), ?_⟩
  intro Y hY
  refine Eq.trans ?_ (h Y hY)
  exact Finset.sum_congr rfl fun w _ =>
    total (K w) (ht w) (Stream.tensor (onWord (slots w) Y))

end QuantumLearning.PaperAudit.Output

#print axioms QuantumLearning.PaperAudit.Output.read
