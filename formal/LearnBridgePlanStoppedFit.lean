import LearnBridgePlanCap
import LearnBridgeDarkUnrestricted

/-!
# A hard cap before any unaffordable batch and an actual positive-mass answer
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

namespace Book
variable (R : Book ι M G)

variable {β ε : ℝ}

def ratio (T : Tuning M G) (ι : Type) [Fintype ι] (s β : ℝ) (j : ℕ) :=
  factor ι M G s (multiple T ι s β j) j

def answer (hm : 0 ≤ M) (β : ℝ) (j : ℕ) (w : R.Scenario) : Model ι M R.s :=
  if R.limit β j < R.total w then blank ι hm R.s else R.solution hm (2*j) (R.read w)

theorem finite_answer (hm : 0 ≤ M) (β : ℝ) (j : ℕ) (w : R.Scenario) :
    ∀ᵐ x ∂(R.answer hm β j w).val.ν, x ∈ R.lattice := by
  rw [answer]
  split
  · simp [blank,vacuum]
  exact R.supported _ _ _

variable [Nonempty ι]

theorem policy (hm : 0 ≤ M) (β : ℝ) (j : ℕ) :
    Info.Policy (Hardware ι M G R.B) (fun f : Model ι M R.s → ℝ => f)
      (R.N+1) (R.limit β j) (fun P f => (R.law P).avg fun w => f (R.answer hm β j w)) :=
  R.routine.truncate _ (blank ι hm R.s) (fun z _ => R.solution hm (2*j) z) _

theorem guarantee (hm : 0 ≤ M) (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2*j)) (hb : 0 < β)
    (he : ratio R.T ι R.s β j * R.δ ≤ ε) :
    (R.law P).avg (fun w => mark (ε < Wick.During.distance G P (R.answer hm β j w).val)) ≤ β := by
  have hh := add_le_add (R.limit_event hp hd hj hb) (R.loss_event hp hd hj hb)
  rw [← Law.add] at hh
  refine ((R.law P).mono ?_).trans (hh.trans (by linarith : β/3 + β/3 ≤ β))
  intro w
  by_cases hu : R.limit β j < R.total w
  · rw [mark_yes hu]
    exact (mark_le _).trans (le_add_of_nonneg_right (mark_pos _))
  by_cases hv : multiple R.T ι R.s β j * R.δ^(2*j) < R.score P (2*j) (R.read w)
  · rw [mark_yes hv]
    exact (mark_le _).trans (le_add_of_nonneg_left (mark_pos _))
  have hk := (hj.exponent hd.positive).1
  have hi := (R.predict hm hp hd (by omega : 1 ≤ j)
    (multiple_pos R.T ι R.s hb j).le (le_of_not_gt hv)).trans he
  rw [answer,ite_eq_right hu,mark_no (not_lt_of_ge hi)]
  exact add_nonneg (mark_pos _) (mark_pos _)

theorem achievable (hm : 0 ≤ M) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2*j)) (hb : 0 < β)
    (he : ratio R.T ι R.s β j * R.δ ≤ ε) :
    Achievable ι M G R.s β ε R.B (R.N+1) (R.limit β j) :=
  ⟨_,R.policy hm β j,fun _ hp => R.guarantee hm hp hd hj hb he⟩

#print axioms finite_answer
#print axioms policy
#print axioms achievable

end Book

end Plan
end Dark
end QuantumLearning.Stationary
