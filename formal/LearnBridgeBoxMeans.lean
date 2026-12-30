import LearnBridgeMeanAmplitude

/-!
# L¹ contractivity and oscillation bounds for one cell
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh
variable {m : ℕ} {r : Cells n m} {F G H : Times n → ℂ}

theorem const_box (c : ℂ) (T : ℝ) (r : Cells n m) :
    IntegrableOn (fun _ => c) (box T r) :=
  integrableOn_const (by rw [box_volume]; finiteness)

theorem boxMean_integral (hT : 0 < T) (hm : 0 < m) (r : Cells n m) (F : Times n → ℂ) :
    (∫ _x in box T r, boxMean T r F) = ∫ x in box T r, F x := by
  rw [setIntegral_const, boxMean, smul_inv_smul₀]
  rw [box_real hT hm]
  exact (pow_pos (step_pos hT hm) _).ne'

theorem const_norm (r : Cells n m) (T : ℝ) (z : ℂ) :
    (∫ _x in box T r, ‖z‖) = ‖∫ _x in box T r, z‖ := by
  rw [setIntegral_const, setIntegral_const, norm_smul, Real.norm_of_nonneg measureReal_nonneg,
    smul_eq_mul]

theorem mean_difference (hT : 0 < T) (hm : 0 < m)
    (hf : IntegrableOn F (box T r)) (hg : IntegrableOn G (box T r)) :
    (∫ _x in box T r, ‖boxMean T r F - boxMean T r G‖) ≤
      ∫ x in box T r, ‖F x - G x‖ := by
  rw [const_norm, integral_sub (const_box _ _ _) (const_box _ _ _),
    boxMean_integral hT hm, boxMean_integral hT hm, ← integral_sub hf hg]
  exact norm_integral_le_integral_norm _

theorem oscillation (hT : 0 < T) (hm : 0 < m) (hf : IntegrableOn F (box T r)) (z : ℂ) :
    (∫ x in box T r, ‖F x - boxMean T r F‖) ≤ 2 * ∫ x in box T r, ‖F x-z‖ := by
  have hc := const_box z T r
  have hb := const_box (boxMean T r F) T r
  have hi : IntegrableOn (fun x => ‖F x-z‖) (box T r) := (Integrable.sub hf hc).norm
  have hk : IntegrableOn (fun _ => ‖z - boxMean T r F‖) (box T r) :=
    (Integrable.sub hc hb).norm
  refine (integral_mono (Integrable.sub hf hb).norm (Integrable.add hi hk)
    (fun x => norm_sub_le_norm_sub_add_norm_sub (F x) z _)).trans ?_
  rw [integral_add' hi hk, two_mul]
  refine add_le_add le_rfl ?_
  rw [const_norm, integral_sub hc hb, boxMean_integral hT hm, norm_sub_rev, ← integral_sub hf hc]
  exact norm_integral_le_integral_norm _

#print axioms mean_difference
#print axioms oscillation

end QuantumLearning.Control
