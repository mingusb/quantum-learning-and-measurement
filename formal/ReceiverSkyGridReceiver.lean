import ReceiverSkyFifteen

/-!
# An ideal binary decision with eleven unrestricted stellar rivals
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

/-- The unselected pulses may be completely arbitrary. -/
def sensorResponse (t : Fin 12) : Tape Times →ₗ[ℝ] ℂ where
  toFun e := gridResponse (dualWeights t) (readGrid e)
  map_add' e f := by
    rw [← respond_add]
    rfl
  map_smul' c e := by
    simp only [gridResponse,readGrid,PiLp.smul_apply,RingHom.id_apply,Complex.real_smul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

def hiddenStars (t : Fin 12) := LinearMap.ker (sensorResponse t)

theorem exact_background (t : Fin 12) (e : Tape Times) :
    e ∈ hiddenStars t ↔ otherStars t e :=
  (full_background t e).symm

def orbitLevel : ℂ := ((unitAction*10^70 : ℝ) : ℂ) / 10^120

theorem orbit_level_ne : orbitLevel ≠ 0 := by
  have ha : unitAction*10^70 ≠ 0 := by have h := unit_pos; positivity
  exact div_ne_zero (by exact_mod_cast ha) (by norm_num)

/-- Index t specifies the target, including its phase and normalization. -/
def gridMatches (t : Fin 12) (F : Times → ℂ) :=
  ∀ j, F (gridSlot j) = encoded (gridCentres t) j / 10^120

theorem grid_action {t : Fin 12} {F : Times → ℂ} (h : gridMatches t F) (j : Fin 15) :
    historyAction F (gridSlot j) = orbitLevel * encoded (gridCentres t) j := by
  rw [sample_scaled,pulseScale,grid_weight,h j,Complex.real_smul]
  simp only [Nat.cast_one,mul_one,orbitLevel]
  ring

theorem exact_pulse_response {t : Fin 12} {F : Times → ℂ} (h : gridMatches t F) :
    sensorResponse t (historyAction F) = orbitLevel * coord pivot := by
  have hp := reads_target t _ (allFilters t) t
  rw [ite_eq_left rfl] at hp
  change gridResponse (dualWeights t) (readGrid (historyAction F)) = _
  rw [← hp]
  simp only [gridResponse,readGrid,grid_action h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem target_visible {t : Fin 12} {F : Times → ℂ} (h : gridMatches t F) :
    historyAction F ∉ hiddenStars t := by
  change sensorResponse t (historyAction F) ≠ 0
  rw [exact_pulse_response h]
  exact mul_ne_zero orbit_level_ne pivot_ne

/-- One decision at a time. Both rival skies may vary independently. -/
theorem twelve_star_test (t : Fin 12) (F : Times → ℂ) (h : gridMatches t F) :
    ∃ p : ℝ, 1/2 < p ∧ ∃ (u : Times → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) (M : Readout Bool),
    ∀ x y : Tape Times, otherStars t x → otherStars t y →
      (tide_reading hu M).law x false = p ∧
      (tide_reading hu M).law (y + historyAction F) true = p := by
  let N := hiddenStars t
  let e := historyAction F
  have hd : 0 < Metric.infDist e (N : Set _) :=
    (N.isClosed_of_finiteDimensional.notMem_iff_infDist_pos N.nonempty).mp (target_visible h)
  have ha : 0 < separation e N := lt_min hd (by positivity)
  have hb : separation e N < π :=
    (angle_range e N).2.trans_lt (by linarith only [Real.pi_pos])
  have hs := Real.sin_pos_of_pos_of_lt_pi ha hb
  obtain ⟨u,hu,M,hm⟩ := tidal_success e N
  exact ⟨odds e N,by unfold odds; linarith only [hs],u,hu,M,
    fun x y hx hy => ⟨(hm x ((exact_background t x).mpr hx)).1,
      (hm y ((exact_background t y).mpr hy)).2⟩⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.exact_background
#print axioms QuantumLearning.Receiver.Decision.Sky.orbit_level_ne
#print axioms QuantumLearning.Receiver.Decision.Sky.grid_action
#print axioms QuantumLearning.Receiver.Decision.Sky.exact_pulse_response
#print axioms QuantumLearning.Receiver.Decision.Sky.target_visible
#print axioms QuantumLearning.Receiver.Decision.Sky.twelve_star_test
