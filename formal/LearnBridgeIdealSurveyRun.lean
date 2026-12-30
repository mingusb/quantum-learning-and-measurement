import LearnBridgeIdealSurveyTrials

/-!
# An actual two-batch program with a prescribed finite-mesh decoder
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout

open scoped Classical
open Calibration ProductTest Samples Bands Tuning

variable {G σ δ C r : ℝ} {J : ℕ} [Nonempty ι]
  (T : Tuning M G) (P : Spectrum ι M)

namespace Plan
variable (U : Plan)
variable {β ε : ℝ} {N : ℕ}
open Operational (clean)
open Fleet

def program : Eval (Spectrum ι M) (U.Record ι) :=
  fun P f => (U.survey T P).avg fun w => f w (U.amount w)

theorem realized :
    Routine (Dark.Hardware ι M G clean) 2 (U.program T) := by
  let Q : U.First → Eval (Spectrum ι M) (U.Record ι) :=
    fun w P f => (U.secondLaw T P w).avg fun y => f ⟨w,y⟩ (U.charge ι w)
  have hq (w : U.First) : Routine (Dark.Hardware ι M G clean) 1 (Q w) :=
    (U.subsequent T w).mapped (fun y => (⟨w,y⟩ : U.Record ι))
  have he := Routine.next (count := fun _ => U.prepaid) (P := U.firstLaw T)
    (U.initial_run T) Q hq
  refine Eq.mp (congrArg (Routine (Dark.Hardware ι M G clean) 2) ?_) he
  funext P f
  simp only [program,survey_avg,amount,due_eq,Q,charge]

def best (hm : 0 ≤ M) (s δ : ℝ) (w : U.Record ι) : Model ι M s :=
  Mesh.fit (U.table T w) hm s δ

def cappedBest (hm : 0 ≤ M) (s δ : ℝ) (N : ℕ) (w : U.Record ι) :=
  if N < U.amount w then blank ι hm s else U.best T hm s δ w

omit [Nonempty ι] in
theorem supported (hm : 0 ≤ M) (s δ : ℝ) (N : ℕ) (w : U.Record ι) :
    ∀ᵐ x ∂(U.cappedBest T hm s δ N w).val.ν, x ∈ Mesh.mesh M s δ := by
  rw [cappedBest]
  split
  · simp [blank,vacuum]
  exact Mesh.fit_supported _ _ _ _

theorem physical (hm : 0 ≤ M) (s δ : ℝ) (N : ℕ) :
    Info.Policy (Dark.Hardware ι M G clean) (fun f : Model ι M s → ℝ => f) 2 N
      (fun P f => (U.survey T P).avg fun w => f (U.cappedBest T hm s δ N w)) :=
  (U.realized T).truncate _ (blank ι hm s) (fun w _ => U.best T hm s δ w) N

#print axioms realized
#print axioms supported
#print axioms physical

end Plan
end Readout
end Wick
end QuantumLearning.Stationary
