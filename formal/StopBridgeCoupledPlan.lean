import StopBridgeCoupled
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

namespace Carry
variable {i j : ℕ}

theorem coupled_plan (v : Fin s.R → ℕ) (z : Ω) (F : Trial s n → Ω) (a : ℝ) :
    Plan true Ω (reserveStock s v) (coupled v z F a) := by
  induction n generalizing v with
  | zero =>
    rw [coupled_const z (F Fin.elim0) F a (takeOr_start v z F)]
    exact idle true (reserve_pos s v) _
  | succ n ih =>
    by_cases hv : ∀ i, 0 < v i
    · rw [coupled_step hv]
      refine .run _ (stock_allowed hv) ?_
      intro i b
      rw [stock_erase hv]
      exact ih _ _
    rw [coupled_const z z F a (takeOr_skip hv z F)]
    exact idle true (reserve_pos s v) _

abbrev Output (m : ℕ) (s : Schedule) := Option (Trial s (attempts m))

def completed (m : ℕ) (s : Schedule) : Trial s (attempts m) → Output m s :=
  takeOr (supply m s) none some

def stopped (m : ℕ) (s : Schedule) (a : ℝ) : Output m s → ℝ → ℝ :=
  coupled (supply m s) none some a

def report (m : ℕ) (s : Schedule) (a : ℝ) : Output m s → ℝ
  | none => a
  | some ω => estimate s (attempts m) a ω

theorem stopped_plan (m : ℕ) (s : Schedule) (a : ℝ) :
    Plan true (Output m s) (remaining m s) (stopped m s a) := by
  refine (coupled_plan (supply m s) none some a).waste ?_
  intro i hi
  rw [(Multiset.mem_replicate.mp hi).2]
  decide

theorem completed_good {ω : Trial s (attempts m)} (hω : ¬ Over m s (digits ω)) :
    completed m s ω = some ω := by
  rw [completed,takeOr,← played,ite_eq_left (actual_enough hω).1]

#print axioms coupled_plan
#print axioms stopped_plan
#print axioms completed_good
end Carry
end QuantumLearning.StopBridge.Circle
