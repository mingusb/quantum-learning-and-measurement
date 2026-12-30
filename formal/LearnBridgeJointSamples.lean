import LearnBridgeGroupStatistics

/-!
# Batch order, varying second-batch spaces and their marginal laws
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Samples
open Calibration ProductTest
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k m : ℕ}

variable {A c q : ℝ}

variable [DecidableEq I] {Z : (i : I) → Y i → Type} [∀ i y, Fintype (Z i y)]
  (P : ∀ i, Law (Y i)) (Q : ∀ i y, Law (Z i y))

abbrev Transcript (Z : (i : I) → Y i → Type) := Σ w : (∀ i, Y i), ∀ i, Z i (w i)

def rounds : Law (Transcript Z) :=
  joint (independent P) (Y := fun w => ∀ i, Z i (w i))
    (fun w => independent (fun i => Q i (w i)))

def cell (r : Transcript Z) (i : I) : Σ y, Z i y := ⟨r.1 i,r.2 i⟩

theorem rounds_avg (F : Transcript Z → ℝ) :
    (rounds P Q).avg F =
      (independent P).avg fun w => (independent (fun i => Q i (w i))).avg fun z => F ⟨w,z⟩ :=
  joint_avg _ _ _

theorem rounds_one (i : I) (F : (Σ y, Z i y) → ℝ) :
    (rounds P Q).avg (fun r => F (cell r i)) = (joint (P i) (Q i)).avg F := by
  rw [rounds_avg,joint_avg]
  refine Eq.trans ?_ (independent_one P i (fun y => (Q i y).avg fun z => F ⟨y,z⟩))
  exact Law.avg_congr _ fun w =>
    independent_one (Y := fun j => Z j (w j)) (fun j => Q j (w j)) i (fun z => F ⟨w i,z⟩)

theorem rounds_sum (F : ∀ i, (Σ y, Z i y) → ℝ) :
    (rounds P Q).avg (fun r => ∑ i, F i (cell r i)) =
      ∑ i, (joint (P i) (Q i)).avg (F i) := by
  rw [Law.sum_avg]
  exact sum_congr rfl fun i _ => rounds_one P Q i (F i)

theorem first_avg (f : (∀ i, Y i) → ℝ) :
    (rounds P Q).avg (fun r => f r.1) = (independent P).avg f := by
  rw [rounds_avg]
  simp only [Law.const]

#print axioms rounds_one
#print axioms rounds_sum
#print axioms first_avg

end Samples
end QuantumLearning.Stationary
