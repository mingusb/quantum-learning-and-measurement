import ReceiverSkyGridReceiver

/-!
# Exact separation of one star from the remaining eleven and the drift
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def gridWeight (t : Fin 12) (i : Fin 15) := coord (dualWeights t i)

theorem peak_power : ∀ t : Fin 12, 0 < (dualWeights t 7).power ∧
    ∀ j, (dualWeights t j).power ≤ (dualWeights t 7).power := by
  decide +kernel

theorem peak_norm (t : Fin 12) :
    0 < ‖gridWeight t 7‖ ∧ ∀ j, ‖gridWeight t j‖ ≤ ‖gridWeight t 7‖ := by
  simp only [gridWeight,Drift.power_norm]
  exact ⟨Real.sqrt_pos.mpr (by exact_mod_cast (peak_power t).1),
    fun j => Real.sqrt_le_sqrt (by exact_mod_cast (peak_power t).2 j)⟩

theorem grid_sum (t : Fin 12) (e : Tape Times) :
    sensorResponse t e = ∑ j, gridWeight t j * e (gridSlot j) := rfl

theorem restrict_grid (e : Tape Times) :
    ∑ i, ‖e (gridSlot i)‖ ≤ ‖e‖ := by
  rw [PiLp.norm_eq_of_L1]
  have he : ∑ i ∈ Finset.univ.image gridSlot, ‖e i‖ = ∑ i, ‖e (gridSlot i)‖ :=
    Finset.sum_image grid_injective.injOn
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)

theorem grid_single (g : Fin 12) (i : Fin 15) (b : ℂ) :
    sensorResponse g (slot (gridSlot i) b) = gridWeight g i * b := by
  simp only [grid_sum]
  change ∑ j, gridWeight g j * (PiLp.single 1 (gridSlot i) b : Tape Times) (gridSlot j) = _
  simp [PiLp.single_apply,grid_injective.eq_iff]

theorem grid_norm (g : Fin 12) (i : Fin 15)
    (hh : ∀ j, ‖gridWeight g j‖ ≤ ‖gridWeight g i‖) (e : Tape Times) :
    ‖sensorResponse g e‖ ≤ ‖gridWeight g i‖ * ‖e‖ := by
  rw [grid_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (restrict_grid e) (norm_nonneg (gridWeight g i)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hh j) (norm_nonneg _)

theorem grid_distance (e : Tape Times) (g : Fin 12) {i : Fin 15}
    (hh : ∀ j, ‖gridWeight g j‖ ≤ ‖gridWeight g i‖)
    (hn : 0 < ‖gridWeight g i‖) :
    Metric.infDist e (hiddenStars g : Set _) = ‖sensorResponse g e‖/‖gridWeight g i‖ := by
  apply le_antisymm
  · let b := sensorResponse g e / gridWeight g i
    let v := slot (gridSlot i) b
    have hv : e - v ∈ hiddenStars g := by
      change sensorResponse g (e - v) = 0
      rw [map_sub,show v = slot _ b by rfl,grid_single]
      unfold b
      rw [mul_div_cancel₀ _ (norm_pos_iff.mp hn),sub_self]
    apply (Metric.infDist_le_dist_of_mem hv).trans
    rw [dist_eq_norm,sub_sub_cancel]
    have he : ‖v‖ = ‖b‖ := PiLp.norm_single 1 (fun _ : Times => ℂ) (gridSlot i) b
    exact (he.trans (norm_div _ _)).le
  · apply (Metric.le_infDist (hiddenStars g).nonempty).mpr
    intro v hv
    have hz : sensorResponse g v = 0 := hv
    have hu := grid_norm g i hh (e-v)
    rwa [map_sub,hz,sub_zero,mul_comm,← dist_eq_norm,← div_le_iff₀ hn] at hu


theorem fifteen_formula {t : Fin 12} {F : Times → ℂ} (h : gridMatches t F) :
    Metric.infDist (historyAction F) (hiddenStars t : Set _) =
      ‖orbitLevel‖ * ‖coord pivot‖ / ‖gridWeight t 7‖ := by
  rw [grid_distance _ t (peak_norm t).2 (peak_norm t).1,exact_pulse_response h,norm_mul]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.peak_power
#print axioms QuantumLearning.Receiver.Decision.Sky.peak_norm
#print axioms QuantumLearning.Receiver.Decision.Sky.grid_sum
#print axioms QuantumLearning.Receiver.Decision.Sky.restrict_grid
#print axioms QuantumLearning.Receiver.Decision.Sky.grid_single
#print axioms QuantumLearning.Receiver.Decision.Sky.grid_norm
#print axioms QuantumLearning.Receiver.Decision.Sky.grid_distance
#print axioms QuantumLearning.Receiver.Decision.Sky.fifteen_formula
