import LearnBridgeMeshAccuracy
import LearnBridgeFitTail

/-!
# Exact fourth-power minimization on a prescribed frequency mesh
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum
open scoped Classical
variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

variable {S : Finset ℤ} (F : Table S ι)

def fourth (X : Grid A ι) :=
  ∑ n : S, ∑ i, ∑ j, ‖F n i j - coefficient X i j n‖^4

theorem fourth_continuous (A : Finset ℝ) : Continuous (fourth (A := A) F) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ =>
      ((continuous_const.sub (continuous_coefficient _ _ _ _)).norm).pow _

theorem fourth_eq {X : Grid A ι} (hx : X ∈ feasible A ι M s) :
    fourth F X = F.residual (realization hx).val := by
  simp only [fourth,Table.residual,mode_eq]

def fit (hm : 0 ≤ M) (s δ : ℝ) : Model ι M s :=
  realization (minimize hm s (fourth_continuous F (mesh M s δ))).choose_spec.1

theorem fit_supported (hm : 0 ≤ M) (s δ : ℝ) :
    ∀ᵐ w ∂(fit F hm s δ).val.ν, w ∈ mesh M s δ :=
  supported _

theorem fit_minimal (hm : 0 ≤ M) {X : Grid (mesh M s δ) ι}
    (hx : X ∈ feasible _ ι M s) :
    F.residual (fit F hm s δ).val ≤ F.residual (realization hx).val := by
  rw [fit,← fourth_eq,← fourth_eq]
  exact (minimize hm s (fourth_continuous F (mesh M s δ))).choose_spec.2 X hx

theorem sum_close (h : P.Close Q 4 δ) (S : Finset ℤ) :
    ∑ n : S, ∑ i, ∑ j, ‖P.mode i j n - Q.mode i j n‖^4 ≤
      (Fintype.card ι:ℝ)^2 * δ^4 := by
  rw [sum_comm]
  refine le_trans (b := ∑ _ : ι, ∑ _ : ι, δ^4) (sum_le_sum fun i _ => ?_) ?_
  · rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    simpa only [← sum_coe_sort S] using h i j S
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact (by ring : (Fintype.card ι:ℝ) * (Fintype.card ι * δ^4) = (Fintype.card ι:ℝ)^2 * δ^4).le

theorem transfer (h : P.Close Q 4 δ) :
    F.residual Q ≤ 8 * (F.residual P + (Fintype.card ι:ℝ)^2 * δ^4) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_close h S))
    (by norm_num : (0:ℝ) ≤ 8))
  simp only [Table.residual,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun n _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [norm_sub_rev (F n i j) (P.mode i j n)]
  exact Table.sub_four (F n i j) (Q.mode i j n) (P.mode i j n)

#print axioms fit_minimal
#print axioms transfer

end Mesh
end Bands
end QuantumLearning.Stationary
