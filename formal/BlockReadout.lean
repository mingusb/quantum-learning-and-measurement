import BlockInteraction

/-!
# Finite POVM readout inside the measurable interaction syntax

Use the uniform reference probability measure, taking the square root
of each effect multiplied by the cardinality. The density convention
therefore gives the exact Born probabilities.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {p : Source B P → Set Ω → ℝ}
  {R : Type u} [Fintype R] [DecidableEq R]
  {root : Stage P PUnit.{u+1}} {a : Pending P M} {ρ : Mat (B × P) → Mat (M × R)}

namespace Interaction

variable [Fintype Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]

private theorem uniform : ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
    ∀ y, μ.real {y} = (Fintype.card Ω : ℝ)⁻¹ := by
  let μ := (Fintype.card Ω : ENNReal)⁻¹ • (Measure.count : Measure Ω)
  refine ⟨μ, ⟨?_⟩, ?_⟩
  · rw [show (Set.univ : Set Ω) = ↑(univ : Finset Ω) by simp, show μ = _ from rfl,
      _root_.smul_apply, smul_eq_mul, Measure.count_apply_finset, card_univ]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  · intro y
    simp [Measure.real_def, μ]

theorem readout (F : Ω → Mat R) (hp : ∀ y, 0 ≤ F y) (ht : ∑ y, F y = 1) :
    Interaction root r a k n ρ (fun X s => ∑ y, s.indicator
      (fun _ => (Matrix.trace (onRight M (F y) * ρ X.val)).re) y) := by
  obtain ⟨μ, hμ, hm⟩ := uniform (Ω := Ω)
  let d : ℝ := Fintype.card Ω
  have hd : 0 < d := by dsimp [d]; positivity
  let K := fun y => CFC.sqrt (d • F y)
  have he (y) : (K y)ᴴ * K y = d • F y := by
    rw [← Matrix.star_eq_conjTranspose, show K y = _ from rfl, (CFC.sqrt_nonneg _).star_eq,
      CFC.sqrt_mul_sqrt_self _ (smul_nonneg hd.le (hp y))]
  let q := fun (y : Ω) (X : Source B P) (s : Set Ω) =>
    s.indicator (fun _ => d * (Matrix.trace (onRight M (F y) * ρ X.val)).re) y
  have hq (X s) : (∫ y, q y X s ∂μ) = ∑ y, s.indicator
      (fun _ => (Matrix.trace (onRight M (F y) * ρ X.val)).re) y := by
    classical
    rw [integral_fintype Integrable.of_finite]
    exact sum_congr rfl fun y _ => by
      rw [hm]
      by_cases hy : y ∈ s
      · simp only [q, Set.indicator_of_mem hy, smul_eq_mul]
        exact inv_mul_cancel_left₀ hd.ne' _
      · simp [q, hy]
  simp_rw [← hq]
  apply Interaction.branch (q := q) (G := PUnit.{u+1}) μ (fun y _ => K y)
  · exact Integrable.of_finite
  · rw [integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_unique, he, hm, smul_smul]
    convert ht using 1
    exact sum_congr rfl fun y _ => by change (d⁻¹ * d) • F y = _; rw [inv_mul_cancel₀ hd.ne', one_smul]
  · exact fun _ _ _ => Integrable.of_finite
  intro y
  have hb (X : Mat (B × P)) :
      (Matrix.trace (instrument (fun _ : PUnit.{u+1} => onRight M (K y)) (ρ X))).re =
      d * (Matrix.trace (onRight M (F y) * ρ X)).re := by
    rw [instrument, Fintype.sum_unique, trace_mul_cycle,
      onRight, conjTranspose_kronecker, ← mul_kronecker_mul,
      conjTranspose_one, one_mul, he]
    have hsub : (1 : Mat M) ⊗ₖ (d • F y) = d • onRight M (F y) := by
      ext
      simp [onRight, mul_left_comm]
    rw [hsub, smul_mul_assoc, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  unfold q
  simp_rw [← hb]
  exact .emit y

end Interaction
end Last

#print axioms Last.Interaction.readout

end QuantumLearning.Block

