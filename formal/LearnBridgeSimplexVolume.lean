import LearnBridgeSimplexPieces

/-!
# Factorial upper bounds for single and paired branch volumes
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}

def closedCube (T : ℝ) (n : ℕ) : Set (Times n) := Set.univ.pi fun _ => Set.Icc 0 T

theorem closed_volume (T : ℝ) (n : ℕ) :
    volume (closedCube T n) = ENNReal.ofReal T ^ n := by
  rw [closedCube, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

theorem simplex_finite (T : ℝ) (n : ℕ) : volume (simplex T n) ≠ ∞ :=
  measure_ne_top_of_subset (show simplex T n ⊆ closedCube T n from Set.inter_subset_left)
    (by rw [closed_volume]; finiteness)

theorem simplex_volume (hT : 0 ≤ T) (n : ℕ) :
    volume.real (simplex T n) ≤ T^n / n.factorial := by
  have h (e : Perm n) : reorder e ⁻¹' simplex T n ⊆ closedCube T n := by
    intro x hx i _
    have he : reorder e x (e.symm i) ∈ Set.Icc 0 T := hx.1 _ (Set.mem_univ _)
    rwa [reorder_eval, Equiv.apply_symm_apply] at he
  have hb : volume (closedCube T n) ≠ ∞ := by rw [closed_volume]; finiteness
  have hh := sorted_volume (s := simplex T n) (fun _ hx => hx.2) (simplex_measurable T n) hb h
  have he : volume.real (closedCube T n) = T^n := by
    rw [Measure.real, closed_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal hT]
  rwa [he] at hh

theorem double_finite (T : ℝ) (q p : ℕ) :
    volume (simplex T q ×ˢ simplex T p) ≠ ∞ := by
  change (volume.prod volume) (simplex T q ×ˢ simplex T p) ≠ ∞
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top (simplex_finite T q) (simplex_finite T p)

theorem double_volume (hT : 0 ≤ T) (q p : ℕ) :
    volume.real (simplex T q ×ˢ simplex T p) ≤
      T^q / q.factorial * (T^p / p.factorial) := by
  change ((volume.prod volume) (simplex T q ×ˢ simplex T p)).toReal ≤ _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  exact mul_le_mul (simplex_volume hT q) (simplex_volume hT p)
    measureReal_nonneg (by positivity)

#print axioms simplex_volume
#print axioms double_volume

end QuantumLearning.Control
