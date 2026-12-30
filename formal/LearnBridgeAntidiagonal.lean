import LearnBridgeResponseBound

/-!
# Regrouping the squared norm of an absolutely summable vector series
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem regroup {f : ℕ → ℕ → ℂ}
    (hf : Summable (fun z : ℕ × ℕ => f z.1 z.2)) :
    (∑' z : ℕ × ℕ, f z.1 z.2) = ∑' n, ∑ q ∈ range (n+1), f q (n-q) := by
  let g := fun z : ℕ × ℕ => f z.1 z.2
  simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ f]
  conv_rhs => enter [1, _]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq g]
  have hs := HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr
    (show Summable g from hf)
  exact hs.tsum_sigma' (fun _ => (hasSum_fintype _).summable)

theorem inner_series [CompleteSpace E] {u : ℕ → E} (hu : Summable (fun n => ‖u n‖)) :
    inner ℂ (∑' n, u n) (∑' n, u n) =
      ∑' n, ∑ q ∈ range (n+1), inner ℂ (u q) (u (n-q)) := by
  have hp := hu.mul_of_nonneg hu (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs := hp.of_norm_bounded (f := fun z : ℕ × ℕ => inner ℂ (u z.1) (u z.2))
    (fun z => norm_inner_le_norm _ _)
  rw [← regroup (f := fun q p => inner ℂ (u q) (u p)) hs, hs.tsum_prod]
  have h₁ (x : E) : inner ℂ x (∑' n, u n) = ∑' n, inner ℂ x (u n) :=
    (innerSL ℂ x).map_tsum hu.of_norm
  have h₂ (x : E) : inner ℂ (∑' n, u n) x = ∑' n, inner ℂ (u n) x :=
    ((innerSL ℂ).flip x).map_tsum hu.of_norm
  rw [h₂]
  simp_rw [h₁]

#print axioms regroup
#print axioms inner_series

end QuantumLearning.Control
