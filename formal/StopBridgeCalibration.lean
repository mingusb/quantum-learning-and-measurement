import StopBridgeReferenceSet
import StopBridgeRelease

/-!
# Calibrating with an independent reference

The reference record may select the subsequent design. The attaining
strategy uses independent reference and signal measurements, with an
initial recorded randomization if needed.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type} [Fintype Ω] {D A : Procedures E}
  {K : Set (E →L[ℝ] ℝ)} {F : E → ℝ}

def Includes (A D : Procedures E) :=
  ∀ (Z : Type) [Fintype Z] (P : Z → E → ℝ), D Z P → A Z P

namespace Reference
variable (R : Reference E Ω)

inductive Paired (D : Procedures E) : (Z : Type) → [Fintype Z] → (Z → E → ℝ) → Prop
  | pair {Z : Type} [Fintype Z] {P : Z → E → ℝ} (hp : D Z P) :
      Paired D (Σ _ : Ω, Z) (independent R.Q P)

inductive Adaptive (A : Procedures E) : (Z : Type) → [Fintype Z] → (Z → E → ℝ) → Prop
  | select {Z : Ω → Type} [∀ i, Fintype (Z i)] {P : ∀ i, Z i → E → ℝ}
      (hp : ∀ i, A (Z i) (P i)) : Adaptive A (Σ i, Z i) (chain R.Q P)
  | random {ι : Type} [Fintype ι] {Z : ι → Type} [∀ i, Fintype (Z i)]
      {P : ∀ i, Z i → E → ℝ} {w : ι → ℝ}
      (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
      (hp : ∀ i, Adaptive A (Z i) (P i)) : Adaptive A (Σ i, Z i) (mixed w P)
  | forget {Z W : Type} [Fintype Z] [Fintype W] {P : Z → E → ℝ} {k : Z → W → ℝ}
      (hk : ∀ z w, 0 ≤ k z w) (ht : ∀ z, ∑ w, k z w = 1)
      (hp : Adaptive A Z P) : Adaptive A W (release P k)

theorem allows_pair (ha : Includes A D) {Z : Type} [Fintype Z] {P : Z → E → ℝ}
    (h : R.Paired D Z P) : R.Adaptive A Z P := by
  cases h with
  | pair hs => exact .select (Z := fun _ => _) fun _ => ha _ _ hs

theorem allows (ha : Includes A D) {Z : Type} [Fintype Z] {P : Z → E → ℝ}
    (h : Draw (R.Paired D) Z P) : R.Adaptive A Z P := by
  cases h with
  | mix _ hw ht hp =>
    apply Adaptive.random (fun i => (hw i).le) ht
    intro i
    exact R.allows_pair ha (hp i)

theorem upper (h : Benchmark D A K F) {Z : Type} [Fintype Z] {P : Z → E → ℝ}
    (hp : R.Adaptive A Z P) : LawBound P (fun v => R.info v + F v) := by
  induction hp with
  | select hn => exact R.lawBound.chain fun i => h.upper_law (hn i)
  | random hw ht _ ih => exact LawBound.mix hw ht ih
  | forget hk ht _ ih => exact ih.release hk ht

theorem benchmark (h : Benchmark D A K F) (ha : Includes A D) :
    Benchmark (R.Paired D) (R.Adaptive A) (combine R.responses K)
      (fun v => R.info v + F v) := by
  refine ⟨R.supports.combine h.toSupports, ?_, fun hp => R.allows ha hp, fun hp => R.upper h hp⟩
  rintro _ ⟨_,⟨Y,hy,rfl⟩,g,hg,r,c,hc,rfl⟩
  obtain ⟨Z,f,P,X,hp,hl,hm⟩ := h.realized g hg
  exact ⟨Σ _ : Ω, Z,inferInstance,_,_,.pair hp,R.law.independent hl,
    Moments.independent R.law hl (R.moments hy) hm hc⟩

theorem calibration [FiniteDimensional ℝ E] (h : Benchmark D A K F) (ha : Includes A D)
    (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → R.info v + F v ≤ R.info w + F w) ∧
      ((R.info v + F v = 0 ∧ risks (R.Adaptive A) g = ∅) ∨
       (0 < R.info v + F v ∧ IsLeast (risks (R.Adaptive A) g) (1 / (R.info v + F v)) ∧
         1 / (R.info v + F v) ∈ risks (Draw (R.Paired D)) g)) :=
  (R.benchmark h ha).exact g hg

end Reference

#print axioms Reference.allows
#print axioms Reference.upper
#print axioms Reference.benchmark
#print axioms Reference.calibration
end QuantumLearning.StopBridge
