import ResetBridgePredictMeasure
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}
open MeasureTheory
variable {T : Type*} [MeasurableSpace T] {μ ν : Measure T}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : T → ℝ} {a b : ℝ}

def TestLoss (V : Submodule ℝ (Mat A)) (B : Procedures (Mat A)) (a b : ℝ)
    (r : Mat A → ℝ) : Prop :=
  ∃ (T : Type) (_ : MeasurableSpace T) (U : Mat A → Measure T) (f : T → ℝ),
    Observable V B U ∧ Measurable f ∧ a ≤ b ∧ (∀ x, f x ∈ Set.Icc a b) ∧
      ∀ X, proc V X → r X = ∫ x, f x ∂U X

omit [Fintype A] [Nonempty A] in
theorem Accuracy.test_loss (h : Accuracy B X Y ε) (hx : proc V X) (hy : proc V Y)
    (hr : TestLoss V B a b r) : |r Y - r X| ≤ (b-a)*ε := by
  obtain ⟨_,_,_,_,hu,hf,hab,hb,he⟩ := hr
  rw [he _ hy,he _ hx]
  exact h.risk hu hx hy hf hab hb

omit [Fintype A] [Nonempty A] in
theorem Accuracy.regret (h : Accuracy B X Y ε) (hx : proc V X) (hy : proc V Y)
    {ι : Type*} {g : ι → Mat A → ℝ} (hg : ∀ i, TestLoss V B a b (g i))
    {i : ι} (hi : ∀ j, g i Y ≤ g j Y + δ) (j : ι) :
    g i X ≤ g j X + δ + 2*(b-a)*ε := by
  linarith only [hi j,(abs_le.mp (h.test_loss hx hy (hg i))).1,
    (abs_le.mp (h.test_loss hx hy (hg j))).2]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Accuracy.decision (h : Accuracy B X Y ε)
    {ι : Type*} {g : ι → Mat A → ℝ} (hg : ∀ i, Event B (g i))
    {i : ι} (hi : ∀ j, g j Y ≤ g i Y + δ) (j : ι) :
    g j X ≤ g i X + δ + 2*ε := by
  linarith only [hi j,(abs_le.mp (h _ (hg j))).1,(abs_le.mp (h _ (hg i))).2]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Accuracy.requirements (h : Accuracy B X Y ε)
    {ι : Type*} {g : ι → Mat A → ℝ} {a b : ι → ℝ}
    (hg : ∀ i, Event B (g i)) (hc : ∀ i, g i Y ∈ Set.Icc (a i+ε) (b i-ε)) (i : ι) :
    g i X ∈ Set.Icc (a i) (b i) := by
  constructor
  · linarith only [(hc i).1,(abs_le.mp (h _ (hg i))).2]
  linarith only [(hc i).2,(abs_le.mp (h _ (hg i))).1]

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.Accuracy.test_loss
#print axioms QuantumLearning.Reset.CalibrationDecisions.Accuracy.regret
#print axioms QuantumLearning.Reset.CalibrationDecisions.Accuracy.decision
#print axioms QuantumLearning.Reset.CalibrationDecisions.Accuracy.requirements
