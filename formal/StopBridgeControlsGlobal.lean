import StopBridgeControlsProtocols
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
open ResetInventory
def optimum (d : ℝ → ℝ) (flex : Bool) (B : Multiset ℕ) :=
  sInf (achievable d flex B)

theorem positive (hd : Loss d) (hc : Circular d) (ht : Continuous d) (hB : Positive B) :
    0 < optimum d flex B := by
  rw [optimum,equality hd hc ht hB]
  apply lt_of_lt_of_le _ (((Fixed.feasible hB flex 0).performs).lower hd ht (Cap.total B))
  have he : 0 ≤ energy B := energy_nonneg B
  exact one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (rate_nonneg _ _) he))

theorem rates (hd : Loss d) (hc : Circular d) (ht : Continuous d) (S : Sequence) :
    Tendsto (fun m => optimum d false (full m (S.schedule m)) * ResetInventory.W m (S.schedule m))
        atTop (𝓝 1) ∧
      Tendsto (fun m => optimum d true (full m (S.schedule m)) *
        ((attempts m : ℝ) * (S.schedule m).H^2)) atTop (𝓝 1) ∧
      Tendsto (fun m => optimum d false (full m (S.schedule m)) /
        optimum d true (full m (S.schedule m)) / Real.log m) atTop (𝓝 (1/4)) := by
  simp only [optimum,equality hd hc ht (full_pos _ _)]
  exact both_rates S hd ht

theorem gain (hd : Loss d) (hc : Circular d) (ht : Continuous d) :
    Tendsto (fun m => optimum d false (stock m) / optimum d true (stock m) / Real.log m)
      atTop (𝓝 (1/4)) :=
  general_price achievable hd hc ht (fun _ _ _ h => lower h) (fun _ _ => upper)

theorem global_price :
    ∃ D : ℕ → Multiset ℕ, (∀ m, Positive (D m) ∧ (D m).sum = m) ∧
      Tendsto (fun m => optimum angular false (D m) /
        optimum angular true (D m) / Real.log m) atTop (𝓝 (1/4)) ∧
      Tendsto (fun m => optimum chord false (D m) /
        optimum chord true (D m) / Real.log m) atTop (𝓝 (1/4)) :=
  ⟨stock,legal_stock,gain angle_loss angular_circular angular_continuous,
    gain chord_loss chord_circular square_chord_continuous⟩

#print axioms positive
#print axioms rates
#print axioms gain
#print axioms global_price
end Controls
end QuantumLearning.StopBridge.Circle
