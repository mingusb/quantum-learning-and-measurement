import StopBridgePhaseInventory
import StopBridgeMeasuredBroad
import StopBridgeControlsGlobal
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumLearning.StopBridge.Prices.Labs

open MeasurablePolicy
variable {m n : ℕ} {t : Tree} {B : Multiset ℕ} {F : Set (List ℕ)}
open Asymptotics Filter Topology

theorem local_prices :
    ((fun m : ℕ => sSup (inventory m) - Real.log m / 4) =O[atTop]
      (fun _ => (1:ℝ))) ∧
    ((fun m : ℕ => sSup (varying m) - (Real.log m + Real.log (Real.log m)) / 4)
      =O[atTop] (fun _ => (1:ℝ))) := by
  simp only [fixed_ratios,all_ratios]
  exact ⟨fixed_asymptotic,all_asymptotic⟩

theorem additional :
    (fun m : ℕ => (sSup (varying m) - sSup (inventory m)) - Real.log (Real.log m) / 4)
      =O[atTop] (fun _ => (1:ℝ)) := by
  simp only [fixed_ratios,all_ratios]
  exact additional_asymptotic

open _root_.QuantumLearning.StopBridge.Circle Circle.Controls

theorem angular_risk :
    ∃ B : ℕ → Multiset ℕ, (∀ m, Positive (B m) ∧ (B m).sum = m) ∧
      Tendsto (fun m => optimum angular false (B m) /
        optimum angular true (B m) / Real.log m) atTop (𝓝 (1/4)) := by
  obtain ⟨S,hs,ha,_⟩ := Circle.Controls.global_price
  exact ⟨S,hs,ha⟩

#print axioms local_prices
#print axioms additional
#print axioms angular_risk
end QuantumLearning.StopBridge.Prices.Labs
