import LearnBridgeWindowResidual

/-!
# Absolute convergence of tapered projections without a uniform bound on partial sums
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dual
namespace Window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℕ} {a b M d u : ℝ} {F U : ℝ → ℂ} {f g : ℝ → E}
    {q r : ℤ → ℂ} {s : Finset ℤ}

def samples (F : ℝ → ℂ) (i : ℤ) := frequency (damped F) (-i)

theorem sample_eq (F : ℝ → ℂ) (i : ℤ) :
    samples F i = (1/2:ℝ) • ∫ t in lags, tone i t * damped F t := by
  rw [samples,frequency,neg_neg]

theorem poly_samples (q : ℤ → ℂ) (s : Finset ℤ) (i : ℤ) :
    samples (poly q s) i = ∑ j ∈ s, q j * samples (tone j) i := by
  have he (t : ℝ) : tone i t * damped (poly q s) t =
      ∑ j ∈ s, q j * (tone i t * damped (tone j) t) := by
    simp only [damped,poly,smul_sum,mul_sum,← mul_smul_comm]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [sample_eq,he]
  rw [integral_finsetSum _ (fun j _ => ((tone_bounded j).damped.modulated i).const_mul _),smul_sum]
  simp only [integral_const_mul,← mul_smul_comm]

theorem samples_tone (j i : ℤ) :
    samples (tone j) i = (1/2:ℝ) • (taper (Real.pi*j-Real.pi*(-i:ℤ)) : ℂ) := by
  rw [← atom_coeff, doubled_coeff]
  rfl

theorem tone_sum (j : ℤ) {x : ℝ} (hx : x ∈ lags) :
    HasSum (fun i => samples (tone j) i * tone (-i) x) (damped (tone j) x) := by
  simp_rw [samples_tone]
  exact (Equiv.neg ℤ).hasSum_iff.mpr (atom_series (Real.pi*j) hx)

theorem tone_absolute (j : ℤ) : Summable (samples (tone j)) := by
  have hv := (tone_sum j (x := 0) (by norm_num [lags])).summable.norm
  simp only [norm_mul,tone_norm,mul_one] at hv
  exact hv.of_norm

theorem synthesis (q : ℤ → ℂ) (s : Finset ℤ) :
    Expansion (poly q s) (samples (poly q s)) (∑ i ∈ s, ‖q i‖) := by
  refine ⟨poly_continuous _ _,poly_limit _ _,?_,fun t ht => ?_⟩
  · simp_rw [funext (poly_samples q s)]
    exact summable_sum fun i _ => (tone_absolute i).mul_left _
  have h := hasSum_sum (s := s) fun i _ => (tone_sum i ht).mul_left (q i)
  simpa only [poly_samples,sum_mul,mul_assoc,damped,poly,smul_sum,← mul_smul_comm] using h

#print axioms tone_sum
#print axioms synthesis

end Window
end Dual
end QuantumLearning.Stationary
