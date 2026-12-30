import LearnBridgePauliEncoding

/-!
# Exact event form of operational distance for the three Pauli axes
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

open Feedback (Instrument outgoing)
open Cq (Post)
open Readout (Detector)
open ProbabilityTheory
universe u
variable {Z : Type*} {M : Z → Device.{u} a} {d n : ℕ}
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I : Type} [Fintype I] [DecidableEq I]
    {P : Z → Cq.State Ω I} {μ : Z → Measure Ω}
    [FiniteDimensional ℂ H] {v : ∀ x, Joint (M x).E (Q H)}
variable (x y z : Z)

def events (T : ℝ) (M : Z → Device.{u} a) (x y : Z) : Set ℝ :=
  insert 0 {d | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Z → Measure Ω) (s : Set Ω),
    Observed T M μ ∧ MeasurableSet s ∧ |(μ x).real s - (μ y).real s| = d}

theorem event_exact (ha : 0 < a) (hT : 0 ≤ T) (M : Z → Device.{u} a) :
    sSup (events T M x y) = distance T M x y := by
  have hu : distance T M x y ∈ upperBounds (events T M x y) := by
    rintro _ (rfl | ⟨Ω,hΩ,μ,s,h,hs,rfl⟩)
    · exact nonnegative x y ha hT M
    exact h.bound x y hs ha hT
  have h0 := le_csSup ⟨_,hu⟩ (Set.mem_insert 0 _)
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) hu)
    (csSup_le (Set.insert_nonempty _ _) ?_)
  rintro _ (rfl | ⟨Ω,I,hΩ,hI,hD,P,h,rfl⟩)
  · exact h0
  refine Cq.half_le _ _ ((h.enlarge.total x).trans (h.enlarge.total y).symm)
    h0 fun J hJ D => ?_
  rw [← D.coin_real,← D.coin_real]
  exact le_csSup ⟨_,hu⟩ (Or.inr ⟨Bool,_,_,{true},h.coin D,measurableSet_singleton true,rfl⟩)

#print axioms event_exact

end Actual
end Spin
end QuantumLearning.Control
