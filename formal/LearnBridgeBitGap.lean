import LearnBridgeBitMean
import LearnBridgeQuadratures

/-!
# Complex coefficient access from two choices of randomized bit
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {δ W : ℝ} {ps : List (Pulse E R)} {qs : List (Pulse F S)} {e : E} {d : F}

def BitGap (ps : List (Pulse E R)) (qs : List (Pulse F S))
    (e : E) (d : F) (δ : ℝ) :=
  ∀ imag x, |x| ≤ 1 → |probability ps e imag x - probability qs d imag x| ≤ δ

theorem coeff_sum (ps : List (Pulse E R)) (he : ‖e‖ = 1) (hx : |x| ≤ 1) :
    Summable (fun j => coeff ps e j * (x : ℂ)^j) := by
  simpa only [smul_eq_mul, mul_comm] using ((coeff_controlled ps he).absolute hx).of_norm

theorem bit_difference (hu : BitGap ps qs e d δ) (he : ‖e‖ = 1) (hd : ‖d‖ = 1)
    (imag : Bool) (hx : |x| ≤ 1) :
    |report imag (∑' j, (coeff ps e j - coeff qs d j) * (x : ℂ)^j)| ≤ 2*δ := by
  simp_rw [sub_mul]
  rw [((coeff_sum ps he hx).tsum_sub (coeff_sum qs hd hx)), map_sub,
    probability_series ps he imag hx, probability_series qs hd imag hx,
    sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (hu imag x hx) (by norm_num)

theorem coeff_global (he : ‖e‖ = 1) (hR : 0 ≤ R) (hw : (R+R)*ps.length ≤ W)
    (j : ℕ) : ‖coeff ps e j‖ ≤ bound W j := by
  refine (coeff_controlled ps he j).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw _) (by positivity)

theorem bit_observed (hu : BitGap ps qs e d δ) (he : ‖e‖ = 1) (hd : ‖d‖ = 1)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hw : (R+R)*ps.length ≤ W)
    (hw' : (S+S)*qs.length ≤ W) :
    Observed (fun j => coeff ps e j - coeff qs d j) W δ := by
  constructor
  · intro j
    exact ((norm_sub_le _ _).trans (add_le_add (coeff_global he hR hw j)
      (coeff_global hd hS hw' j))).trans_eq (by unfold majorant bound; ring)
  intro x hx
  exact ⟨bit_difference hu he hd false hx, bit_difference hu he hd true hx⟩

#print axioms bit_observed

end QuantumLearning.Control.Probe
