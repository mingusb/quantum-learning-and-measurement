import PaperJointDesign

/-!
# Equal-prior accuracy and the fraction of advantage retained
-/

noncomputable section
namespace QuantumLearning.PaperJoint

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open CombFactor WordFamily WordBinary

/-- The factor of six applies to probability above chance. -/
theorem advantage_to_accuracy {p q : ℝ} (h : (p - 1/2)/6 ≤ q - 1/2) :
    1/2 + (p - 1/2)/6 ≤ q ∧ (80/100 ≤ p → 55/100 ≤ q) ∧
    (0.500006 ≤ p → 0.500001 ≤ q) := by
  refine ⟨by linarith only [h], ?_, ?_⟩ <;> intro h₀ <;> linarith only [h,h₀]

/-- A preselected laboratory for the two fixed hypotheses. No smooth curve
or information parameter is needed. The success threshold holds against
every binary tester, in particular one with adaptive slot selection. -/
theorem eighty_to_fifty_five {ι Ω : Type} [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    {P : ι → List Port} {X Y : ∀ i, Sq (P i) ℂ} (slots : Ω → Finset ι)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) (hy : ∀ i, proc (portSpace (P i)) (Y i)) :
    ∃ (w : Ω) (a b : ∀ i : slots w, Arm (P i)) (u : ℂ),
      u * conj u = 1 ∧
      (∃ c, ∀ z, realizes (fun i : slots w => P i) (onWord (slots w) X) c z) ∧
      (∃ c, ∀ z, realizes (fun i : slots w => P i) (onWord (slots w) Y) c z) ∧
      ∀ {m : ℕ} (e : Fin m ≃ slots w) (c d : ∀ i : slots w, Circuit (P i))
        (z z' : slots w → ℂ),
        realizes (fun i : slots w => P i) (onWord (slots w) X) c z →
        realizes (fun i : slots w => P i) (onWord (slots w) Y) d z' →
        ∀ H : ∀ w, Bool → Mat (Row (wiresOf P) (slots w)), Test slots (spaces P) H →
          let p := balanced (accept slots H X) (accept slots H Y)
          let q := balanced (sequential e a b c z u) (sequential e a b d z' u)
          q = balanced (parallel e a b c z u) (parallel e a b d z' u) ∧
          1/2 + (p - 1/2)/6 ≤ q ∧ (80/100 ≤ p → 55/100 ≤ q) ∧
          (0.500006 ≤ p → 0.500001 ≤ q) := by
  obtain ⟨w,⟨a,b,u,hu,_,h⟩,hX,hY⟩ := network_sixth (P := P) slots ha ho hx hy
  refine ⟨w,a,b,u,hu,hX,hY,?_⟩
  intro m e c d z z' hc hd H hH p q
  constructor
  · rw [readouts_eq e a b c z u hc.1,readouts_eq e a b d z' u hd.1]
  apply advantage_to_accuracy
  have he := (le_abs_self _).trans (le_familyT hH hx hy)
  dsimp only [balanced,p,q]
  linarith only [he,(h m e c d z z' hc hd).1]

end QuantumLearning.PaperJoint

#print axioms QuantumLearning.PaperJoint.advantage_to_accuracy
#print axioms QuantumLearning.PaperJoint.eighty_to_fifty_five
