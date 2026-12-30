import StopBridgeRiskSqueeze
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

open Carry
variable (S : Sequence)

variable {d : ℝ → ℝ}

theorem declared_energy (hd : Loss d) (ht : Continuous d) :
    Tendsto (fun m => minimax d false (full m (S.schedule m)) * W m (S.schedule m))
      atTop (𝓝 1) := by
  have hh := (declared_asymptotic S hd ht).mul S.ratio
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [stages S] with m h
  rw [mul_assoc]
  exact congrArg (_ * ·) (mul_div_cancel₀ _ h.declared_pos.ne')

theorem minimax_ratio (hd : Loss d) (ht : Continuous d) :
    Tendsto (fun m => minimax d false (full m (S.schedule m)) /
      minimax d true (full m (S.schedule m)) / Real.log m) atTop (𝓝 (1/4)) := by
  have hh := ((declared_asymptotic S hd ht).div
    (stopped_asymptotic S hd ht) one_ne_zero).mul S.asymptotic
  rw [div_one,one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [stages S] with m h
  have hp := h.declared_pos
  have ht' := (S.schedule m).positive
  rw [Pi.div_apply,precision_eq]
  field_simp

theorem both_rates (hd : Loss d) (ht : Continuous d) :
    Tendsto (fun m => minimax d false (full m (S.schedule m)) * W m (S.schedule m))
        atTop (𝓝 1) ∧
      Tendsto (fun m => minimax d true (full m (S.schedule m)) *
        ((attempts m : ℝ) * (S.schedule m).H^2)) atTop (𝓝 1) ∧
      Tendsto (fun m => minimax d false (full m (S.schedule m)) /
        minimax d true (full m (S.schedule m)) / Real.log m) atTop (𝓝 (1/4)) :=
  ⟨declared_energy S hd ht,stopped_asymptotic S hd ht,minimax_ratio S hd ht⟩

#print axioms declared_energy
#print axioms minimax_ratio
#print axioms both_rates
end QuantumLearning.StopBridge.Circle
