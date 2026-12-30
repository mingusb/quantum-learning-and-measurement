import LearnBridgeCalibrationClass
import Mathlib.Analysis.Complex.Basic

/-!
# Trace-density bounds for observation trajectories

Columns index the accessible input. Rows index the output and hidden Kraus
label together. Between observations the coordinates can be regrouped
and evolved by any isometry of the enlarged joint state.
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Kraus

universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {b l k r : ℕ}

def mass (v : Fin k → E) := ∑ i, ‖v i‖^2

def trace (A : Fin r → Fin b → ℂ) := ∑ j, ∑ i, ‖A j i‖^2

def applyStack (A : Fin r → Fin b → ℂ) (v : Fin b → E) (j : Fin r) :=
  ∑ i, A j i • v i

omit [NormedSpace ℂ E] in
theorem mass_nonneg (v : Fin k → E) : 0 ≤ mass v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem stack_bound (A : Fin r → Fin b → ℂ) (v : Fin b → E) :
    mass (applyStack A v) ≤ trace A * mass v := by
  rw [trace,Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  have h := norm_sum_le univ (fun i => A j i • v i)
  simp_rw [norm_smul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖A j i‖) (fun i => ‖v i‖))

inductive Path (b : ℕ) : ℕ → {E : Type u} → [NormedAddCommGroup E] →
    [NormedSpace ℂ E] → {k : ℕ} → (Fin k → E) → Prop
  | start {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
      (v : Fin k → E) (hv : mass v = 1) : Path b 0 v
  | next {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] {k l r : ℕ} {v : Fin k → E}
      (h : Path b l v) (U : (Fin k → E) → Fin b → F)
      (hu : ∀ w, mass (U w) ≤ mass w) (A : Fin r → Fin b → ℂ)
      (ht : trace A ≤ b) : Path b (l+1) (applyStack A (U v))

theorem Path.bound {v : Fin k → E} (h : Path b l v) : mass v ≤ (b:ℝ)^l := by
  induction h with
  | start v hv => simp [hv]
  | next h U hu A ht ih =>
    rw [pow_succ']
    exact (stack_bound A _).trans
      (mul_le_mul ht ((hu _).trans ih) (mass_nonneg _) (by positivity))

def Weight (b l : ℕ) (p : ℝ≥0∞) :=
  ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (k : ℕ)
    (v : Fin k → E), Path b l v ∧ p = ENNReal.ofReal (mass v)

theorem Weight.bound {p : ℝ≥0∞} (h : Weight.{u} b l p) :
    p ≤ ENNReal.ofReal ((b:ℝ)^l) := by
  obtain ⟨E,i,j,k,v,hv,rfl⟩ := h
  exact ENNReal.ofReal_le_ofReal hv.bound

#print axioms stack_bound
#print axioms Path.bound
#print axioms Weight.bound

end QuantumLearning.Calibration.Kraus
