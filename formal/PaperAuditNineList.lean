import PaperAuditNineChoice
import WordFamilyList

/-!
# The same factor for a list of independent sensors
-/

noncomputable section
namespace QuantumLearning.Nine

open _root_.Phase _root_.Phase.Metrology Matrix WordArms WordContour WordFamily
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {S : Stream.Spaces n}
    {X D : ∀ i, Mat (n i)} {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}

theorem list_nine [∀ i, Nonempty (n i)] (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    let M₂ := max (∑ i, jStar (S i) (f t i) (D i)) (Stream.rSigma S (f t) D ^ 2)
    M₂ ≤ Stream.jAll S (f t) D ∧ Stream.jAll S (f t) D ≤ 9*M₂ := by
  have h := nine hv ht hp hf (fun _ : Unit => Ordered.sites (Function.Embedding.refl ι))
  unfold optimum at h
  rw [← Ordered.values_eq (fun _ : Unit => Function.Embedding.refl ι),list_values S (fun i => (hp t ht i).1) hf, list_benchmark] at h
  exact h

#print axioms list_nine
end QuantumLearning.Nine
