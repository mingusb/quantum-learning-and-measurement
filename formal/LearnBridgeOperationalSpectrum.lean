import LearnBridgeEventDetector

/-!
# Operational distance over actual final events including internal observations
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}
open Readout (Budget)
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex small_comp)
open Control.Probe (Op)
variable {I : Type} [Fintype I]

open ProbabilityTheory Calibration
open Control.Feedback (comp_apply real_integrable real_integral mix_vanishing)
variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {A : Budget ι G} {μ : X → Measure Ω} {ν : Measure Y}

open Readout

def gaps (G : ℝ) (D : X → Spectrum ι M) (x y : X) :=
  insert (0:ℝ) {z | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : X → Measure Ω) (s : Set Ω),
    Recorded G D μ ∧ MeasurableSet s ∧ z = |(μ x).real s - (μ y).real s|}

def operational (G : ℝ) (D : X → Spectrum ι M) (x y : X) := sSup (gaps G D x y)

def distance (G : ℝ) (P Q : Spectrum ι M) := operational G id P Q

theorem gaps_bound (G : ℝ) (D : X → Spectrum ι M) (x y : X) :
    eventDistance G (D x) (D y) ∈ upperBounds (gaps G D x y) := by
  rintro _ (rfl | ⟨Ω,hΩ,μ,s,h,hs,rfl⟩)
  · exact eventDistance_nonneg _ _ _
  exact h.event x y hs

theorem operational_le (G : ℝ) (D : X → Spectrum ι M) (x y : X) :
    operational G D x y ≤ eventDistance G (D x) (D y) :=
  csSup_le (Set.insert_nonempty _ _) (gaps_bound G D x y)

theorem operational_nonneg (G : ℝ) (D : X → Spectrum ι M) (x y : X) :
    0 ≤ operational G D x y :=
  le_csSup ⟨_,gaps_bound G D x y⟩ (Set.mem_insert _ _)

theorem Recorded.bound (h : Recorded G D μ) (x y : X) {s : Set Ω} (hs : MeasurableSet s) :
    |(μ x).real s - (μ y).real s| ≤ operational G D x y :=
  le_csSup ⟨_,gaps_bound G D x y⟩ (Or.inr ⟨Ω,_,μ,s,h,hs,rfl⟩)

theorem operational_symm (G : ℝ) (D : X → Spectrum ι M) (x y : X) :
    operational G D x y = operational G D y x := by
  suffices h : gaps G D x y = gaps G D y x by rw [operational,operational,h]
  ext d
  constructor <;> rintro (rfl | ⟨Ω,hΩ,μ,s,h,hs,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨Ω,_,μ,s,h,hs,abs_sub_comm _ _⟩
  · exact Or.inl rfl
  exact Or.inr ⟨Ω,_,μ,s,h,hs,abs_sub_comm _ _⟩

theorem operational_triangle (G : ℝ) (D : X → Spectrum ι M) (x y z : X) :
    operational G D x z ≤ operational G D x y + operational G D y z := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl | ⟨Ω,hΩ,μ,s,h,hs,rfl⟩)
  · exact add_nonneg (operational_nonneg _ _ _ _) (operational_nonneg _ _ _ _)
  exact (abs_sub_le _ ((μ y).real s) _).trans (add_le_add (h.bound x y hs) (h.bound y z hs))

theorem setup_le {α : Type} [Fintype α] [DecidableEq α]
    (S : Setup ι α G) (D : X → Spectrum ι M) (x y : X) :
    |S.probability (D x) - S.probability (D y)| ≤ operational G D x y := by
  simpa only [Setup.reports_yes] using
    (S.recorded D).bound x y (measurableSet_singleton true)

theorem questions (T : Tuning M G) (D : X → Spectrum ι M) :
    Contractive (T.settings D) (operational G D) :=
  fun q x y => setup_le (T.test q.1 q.2) D x y

theorem operational_four {p : ℕ} {e : ℝ} {x y : X} (G : ℝ)
    (h : (D x).Close (D y) p e) (hp : 1 ≤ p) (he : 0 ≤ e) :
    operational G D x y ≤ Receiver.scale p M G * e :=
  (operational_le G D x y).trans (event_four G h hp he)

#print axioms Recorded.bound
#print axioms questions
#print axioms operational_four

end During
end Wick
end QuantumLearning.Stationary
