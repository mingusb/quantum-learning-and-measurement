import LearnBridgeLineSeparation

/-!
# Recording selected output events and transporting disjointness through a policy
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Info
open ProductTest

variable {Z I J O : Type} {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}
    {r N : ℕ}

theorem Policy.observe (P : Policy S f r N K) (e : J → I) :
    Policy S (fun j o => f (e j) o) r N (fun z j => K z (e j)) := by
  induction P with
  | finish o => exact .finish o
  | lottery μ K hi _ ih =>
    exact .lottery μ (fun y z j => K y z (e j)) (fun z j => hi z (e j)) ih
  | step D K _ ih => exact .step D (fun y z j => K y z (e j)) ih
  | cap hr hn _ ih => exact .cap hr hn ih

theorem Policy.disjoint (P : Policy S f r N K) (i j : I)
    (hf : ∀ o, f i o + f j o ≤ 1) (z : Z) : K z i + K z j ≤ 1 := by
  induction P with
  | finish o => exact hf o
  | lottery μ K hi _ ih =>
    rw [← integral_add (hi z i) (hi z j)]
    exact (integral_mono ((hi z i).add (hi z j)) (integrable_const (1:ℝ)) ih).trans_eq
      (by simp)
  | step D K _ ih =>
    rw [← Law.add]
    exact Law.upper _ ih
  | cap _ _ _ ih => exact ih

#print axioms Policy.observe
#print axioms Policy.disjoint

end Info
end QuantumLearning.Stationary
