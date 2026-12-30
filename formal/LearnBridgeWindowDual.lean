import LearnBridgeWindowExponent

/-!
# Standalone ordered estimate with the full tapered Fourier norm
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
variable {h c : ℝ}

theorem modes_square (hF : Bounded F) : Summable (power (modes F) 2) := by
  have hs := (Equiv.neg ℤ).hasSum_iff.mpr (parseval hF.damped)
  have ht : Summable (fun i => ‖samples F i‖^2) := hs.summable
  have he (i : ℤ) : power (modes F) 2 i = 4 * ‖samples F i‖^2 := by
    rw [sample_eq,power,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [modes]
    ring
  simp_rw [funext he]
  exact ht.mul_left _

theorem ordered_real (hF : Bounded F) (hf : Test time f 1) (hg : Test time g 1)
    (hh : 2 ≤ h) :
    ‖∫ z in triangle 0 1, F (z.1-z.2) * inner ℂ (f z.1) (g z.2)‖ ≤
      constant ⌈h⌉₊ * seqNorm (modes F) h := by
  have hp : 0 < h := by linarith
  have hx := raise_summable zero_lt_two hh (modes_square hF)
  have hn : 2 ≤ ⌈h⌉₊ := by exact_mod_cast hh.trans (Nat.le_ceil h)
  exact unnormalized hF hf hg (ceil_price hp (seqNorm_nonneg _ _) hx
    (Real.rpow_inv_rpow (total_nonneg _ _) hp.ne').symm.le) (seqNorm_nonneg _ _) hn

theorem ordered_four (hF : Measurable F) (hb : ∀ t ∈ lags, ‖F t‖ ≤ M)
    (hf : Test time f 1) (hg : Test time g 1) :
    ‖∫ z in triangle 0 1, F (z.1-z.2) * inner ℂ (f z.1) (g z.2)‖ ≤
      constant 4 * (∑' n : ℤ, ‖∫ t in lags, (1-|t|) • F t * tone n t‖^4) ^ ((1:ℝ)/4) := by
  have he := ordered_real (h := 4) ⟨hF,M,hb⟩ hf hg (by norm_num)
  have hm (n : ℤ) : modes F n = ∫ t in lags, (1-|t|) • F t * tone n t := by
    unfold modes damped triangular
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  norm_num [seqNorm,total,power,hm] at he
  simpa [one_div] using he

#print axioms ordered_real
#print axioms ordered_four

end Window
end Dual
end QuantumLearning.Stationary
