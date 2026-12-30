import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

theorem reflection (w z : ℂ) :
    ‖1 - conj z * w‖^2 - ‖w - z‖^2 = (1 - ‖w‖^2) * (1 - ‖z‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_conj,Complex.normSq_one,map_mul,starRingEnd_self_apply,one_mul,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem reflected_nonneg (hw : w ∈ ball (0:ℂ) 1) (hz : z ∈ ball (0:ℂ) 1) :
    0 ≤ log ‖Complex.canonicalFactor 1 z w‖ := by
  by_cases he : w = z
  · simp [he]
  rw [Complex.canonicalFactor_apply,Complex.ofReal_one,one_pow,one_mul,norm_div]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply Real.log_nonneg
  rw [le_div_iff₀ hp,one_mul,← sq_le_sq₀ hp.le (norm_nonneg _),← sub_nonneg,reflection]
  rw [mem_ball,dist_zero_right] at hw hz
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw.le))
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz.le))

def inside (f : ℂ → ℂ) := AnalyticOnNhd ℂ f (closedBall 0 1)

def logMean (f : ℂ → ℂ) (w : ℂ) :=
  circleAverage (poissonKernel 0 w • (fun z => Real.log ‖f z‖)) 0 1

theorem formula (hf : inside f) (hw : w ∈ ball (0:ℂ) 1) (hn : f w ≠ 0) :
    log ‖f w‖ = logMean f w - ∑ᶠ z : ℂ,
      (MeromorphicOn.divisor f (ball 0 1) z : ℝ) * log ‖Complex.canonicalFactor 1 z w‖ := by
  unfold inside at hf
  have ha := hf w (ball_subset_closedBall hw)
  have ht := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt hw
    (ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn) hf.meromorphicOn
  simpa only [ha.meromorphicTrailingCoeffAt_of_ne_zero hn,sub_zero,logMean] using ht

theorem jensen (hf : inside f) (hw : w ∈ ball (0:ℂ) 1) (hn : f w ≠ 0) :
    log ‖f w‖ ≤ logMean f w := by
  rw [formula hf hw hn]
  apply sub_le_self
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ ball (0:ℂ) 1
  · have hd : 0 ≤ MeromorphicOn.divisor f (ball 0 1) z :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg (AnalyticOnNhd.mono hf ball_subset_closedBall) z
    exact mul_nonneg (by exact_mod_cast hd) (reflected_nonneg hw hz)
  rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,Int.cast_zero,zero_mul]

theorem root_free (hf : inside f) (hw : w ∈ ball (0:ℂ) 1)
    (hn : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 0) : log ‖f w‖ = logMean f w := by
  rw [formula hf hw (hn _ hw)]
  suffices ∀ z : ℂ, MeromorphicOn.divisor f (ball 0 1) z = 0 by simp [this]
  intro z
  by_cases hz : z ∈ ball (0:ℂ) 1
  · have ha := hf z (ball_subset_closedBall hz)
    rw [MeromorphicOn.divisor_apply
      (AnalyticOnNhd.mono hf ball_subset_closedBall).meromorphicOn hz,
      ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hn _ hz)]
    simp
  exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz

#print axioms jensen
#print axioms root_free
end Phase.Certification.Integrated
