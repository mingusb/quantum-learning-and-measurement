import ReceiverDecisionSignLine

/-!
# The field enters affinely and the instantaneous cost is homogeneous on lines
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def onLines (c : E → E → ℝ) := ∀ x h : E, ∀ r s : ℝ,
  c (x+r • h) (x+s • h) = |r-s| * c (x+h) x

structure AffineDrive (P : Segment E H) : Prop where
  mid : ∀ x h t, ∀ v : H, P.energy (x+h) t v + P.energy (x-h) t v =
    P.energy x t v + P.energy x t v
  lines : ∀ t, onLines (fun x y => P.rate x y t)
  positive : ∀ x y, ∀ t ∈ Icc 0 P.time, 0 ≤ P.rate x y t

def expense (P : Segment E H) (t : ℝ) (x y : E) := ∫ r in (0:ℝ)..t, P.rate x y r

theorem expense_lines {P : Segment E H} (hP : AffineDrive P) (t : ℝ) :
    onLines (expense P t) := by
  intro x h r s
  unfold expense
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun z _ => hP.lines z _ _ _ _)

theorem expense_pos {P : Segment E H} (hP : AffineDrive P) (x y : E)
    {t : ℝ} (ht : t ∈ Icc 0 P.time) : 0 ≤ expense P t x y := by
  exact intervalIntegral.integral_nonneg ht.1
    (fun s hs => hP.positive x y s ⟨hs.1,hs.2.trans ht.2⟩)

theorem expense_le {P : Segment E H} (hP : AffineDrive P) (x y : E)
    {t : ℝ} (ht : t ∈ Icc 0 P.time) : expense P t x y ≤ cost P x y := by
  have h := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) ht.2
    (fun s (hs : s ∈ Icc t P.time) => hP.positive x y s ⟨ht.1.trans hs.1,hs.2⟩)
  unfold cost expense
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((P.smooth x y).intervalIntegrable 0 t) ((P.smooth x y).intervalIntegrable t P.time)]
  exact le_add_of_nonneg_right h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem expense_deriv (P : Segment E H) (x y : E) (t : ℝ) :
    HasDerivAt (fun u => expense P u x y) (P.rate x y t) t :=
  intervalIntegral.integral_hasDerivAt_right ((P.smooth x y).intervalIntegrable _ _)
    ((P.smooth x y).stronglyMeasurableAtFilter _ _) (P.smooth x y).continuousAt

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.expense_lines
#print axioms QuantumLearning.Receiver.Decision.expense_pos
#print axioms QuantumLearning.Receiver.Decision.expense_le
#print axioms QuantumLearning.Receiver.Decision.expense_deriv

