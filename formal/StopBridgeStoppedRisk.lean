import StopBridgeCoupledError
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

namespace Stage
variable (h : Stage m s)
include h

variable {d : ℝ → ℝ}
open Carry

theorem stopped_guarantee (hd : Loss d) :
    Guarantees d true (full m s) ((1 + slack m) / precision m s + penalty m) := by
  have hb := add_nonneg (budget_nonneg m s)
    (mul_nonneg (sq_nonneg π) (show 0 ≤ tailBound m from (Real.exp_pos _).le))
  have hc := h.withPilot hd hb (stopped m s) (report m s) (stopped_plan m s)
    (fun _ _ hx => conditional hd h hx)
  rw [← h.decompose] at hc
  refine hc.weaken ?_
  rw [Carry.budget,penalty]
  exact le_of_eq (by ring)

theorem stopped_risk (hd : Loss d) (ht : Continuous d) :
    1 / (1 + (1 + Real.log m / 4) * W m s) ≤ minimax d true (full m s) ∧
      minimax d true (full m s) ≤ (1 + slack m) / precision m s + penalty m :=
  ⟨h.flexible_lower hd ht,(h.stopped_guarantee hd).le hd ht⟩

theorem positive (hd : Loss d) (ht : Continuous d) (flex : Bool) :
    0 < minimax d flex (full m s) := by
  apply lt_of_lt_of_le _ (h.information_lower hd ht flex)
  exact one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (rate_nonneg _ _) (Nat.cast_nonneg _)))

#print axioms stopped_guarantee
#print axioms stopped_risk
#print axioms positive
end Stage
end QuantumLearning.StopBridge.Circle
