import StopBridgeGlobal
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

open scoped Classical

def stock (m : ℕ) : Multiset ℕ :=
  if Stage m (canonical.schedule m) then full m (canonical.schedule m)
  else Multiset.replicate m 1

theorem legal_stock (m : ℕ) : Positive (stock m) ∧ (stock m).sum = m := by
  unfold stock
  split
  · rename_i h
    exact ⟨full_pos _ _,h.full_budget⟩
  refine ⟨fun i hi => ?_,by simp⟩
  rw [(Multiset.mem_replicate.mp hi).2]
  decide

theorem stock_gain {d : ℝ → ℝ} (hd : Loss d) (ht : Continuous d) :
    Tendsto (fun m => minimax d false (stock m) / minimax d true (stock m) / Real.log m)
      atTop (𝓝 (1/4)) := by
  refine (minimax_ratio canonical hd ht).congr' ?_
  filter_upwards [stages canonical] with m h
  rw [stock,ite_eq_left h]

theorem stock_positive {d : ℝ → ℝ} (hd : Loss d) (ht : Continuous d) :
    ∀ᶠ m in atTop, ∀ flex, 0 < minimax d flex (stock m) := by
  filter_upwards [stages canonical] with m h
  rw [stock,ite_eq_left h]
  exact h.positive hd ht

theorem square_chord_continuous : Continuous chord :=
  continuous_const.mul (continuous_const.sub Real.continuous_cos)

theorem angular_gain :
    Tendsto (fun m => minimax angular false (stock m) /
      minimax angular true (stock m) / Real.log m) atTop (𝓝 (1/4)) :=
  stock_gain angle_loss angular_continuous

theorem chord_gain :
    Tendsto (fun m => minimax chord false (stock m) /
      minimax chord true (stock m) / Real.log m) atTop (𝓝 (1/4)) :=
  stock_gain chord_loss square_chord_continuous

theorem global_price :
    ∃ D : ℕ → Multiset ℕ, (∀ m, Positive (D m) ∧ (D m).sum = m) ∧
      Tendsto (fun m => minimax angular false (D m) /
        minimax angular true (D m) / Real.log m) atTop (𝓝 (1/4)) ∧
      Tendsto (fun m => minimax chord false (D m) /
        minimax chord true (D m) / Real.log m) atTop (𝓝 (1/4)) :=
  ⟨stock,legal_stock,angular_gain,chord_gain⟩

#print axioms legal_stock
#print axioms stock_positive
#print axioms angular_gain
#print axioms chord_gain
#print axioms global_price
end QuantumLearning.StopBridge.Circle
