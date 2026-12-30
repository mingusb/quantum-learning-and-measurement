import ReceiverSkyGridDistance
import ReceiverSkySlotError

/-!
# Attainable uniform cancellation thresholds for the five and fifteen sample tests
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

/-- Pointwise errors in the five complex target samples only.
The nuisance shapes are fixed. -/
theorem five_error_threshold (i j : Fin 12) (hn : i ≠ j) (r : ℝ) :
    canErase (coefficient (nominal j)) (nominal i) r ↔
      ‖detPair (nominal i) (nominal j)‖ / budget (coefficient (nominal j)) ≤ r := by
  have he : probe (coefficient (nominal j)) (nominal i) =
      detPair (nominal i) (nominal j) := (expanded_det _ _).symm
  have h : probe (coefficient (nominal j)) (nominal i) ≠ 0 := he.symm ▸ independent_pair i j hn
  rw [exact_uniform_error _ _ (nonzero_budget h),he]

theorem grid_critical (i : Fin 12) :
    probe (gridWeight i) (encoded (gridCentres i)) = coord pivot := by
  have hp := reads_target i _ (allFilters i) i
  rw [ite_eq_left rfl] at hp
  exact hp

theorem grid_error_threshold (i : Fin 12) (r : ℝ) :
    canErase (gridWeight i) (encoded (gridCentres i)) r ↔
      ‖coord pivot‖ / budget (gridWeight i) ≤ r := by
  have h : probe (gridWeight i) (encoded (gridCentres i)) ≠ 0 := by
    rw [grid_critical]; exact pivot_ne
  rw [exact_uniform_error _ _ (nonzero_budget h),grid_critical]

def gridField (t : Fin 12) : Trace15 :=
  fun j => encoded (gridCentres t) j / 10^120

theorem field_error_threshold (t : Fin 12) (r : ℝ) :
    canErase (gridWeight t) (gridField t) r ↔
      (‖coord pivot‖ / (10:ℝ)^120) / budget (gridWeight t) ≤ r := by
  have h : probe (gridWeight t) (encoded (gridCentres t)) ≠ 0 := by
    rw [grid_critical]; exact pivot_ne
  have he : probe (gridWeight t) (gridField t) =
      probe (gridWeight t) (encoded (gridCentres t)) / 10^120 := by
    simp only [probe,gridField,Finset.sum_div,mul_div_assoc]
  rw [exact_uniform_error _ _ (nonzero_budget h),he,grid_critical,norm_div,norm_pow]
  norm_num

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.five_error_threshold
#print axioms QuantumLearning.Receiver.Decision.Sky.grid_critical
#print axioms QuantumLearning.Receiver.Decision.Sky.grid_error_threshold
#print axioms QuantumLearning.Receiver.Decision.Sky.field_error_threshold
