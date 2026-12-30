import LearnBridgeGateTrim

/-!
# Exact stage growth and logarithmic bounds on the sum of stage sizes
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0:ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}

theorem Trim.log_lower (hl : Trim x N L) : 1/2 ≤ Real.log x := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2) hl.size
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at he
  linarith

theorem Trim.log_pos (hl : Trim x N L) : 0 < Real.log x := by linarith [hl.log_lower]

theorem Trim.bound (hl : Trim x N L) (hi : i ≤ L) :
    step x L i ≤ 2 * Real.log x := by
  have hh := hl.adapt.upper hi
  rw [ceiling,Info.depth,Info.depth] at hh
  change 4 * step x L i ≤ _ at hh
  rcases le_total 1 (Real.log x) with h | h
  · rw [max_eq_right h] at hh
    linarith
  rw [max_eq_left h] at hh
  linarith [hl.log_lower]

theorem Trim.minimum (hl : Trim x N L) (i : ℕ) : 1 ≤ step x L i :=
  Info.depth_one _ hl.adapt.large.le

theorem Trim.ratio (hl : Trim x N L) (hi : i < L) (hi' : 0 < i) :
    2 * step x L i ≤ step x L (i+1) := by
  have hp := zero_lt_one.trans_le (hl.minimum (i+1))
  rw [hl.advance hi hi']
  have hu := Real.log_le_sub_one_of_pos (show 0 < step x L (i+1) / 2 by positivity)
  rw [Real.log_div hp.ne' (by norm_num : (2:ℝ) ≠ 0)] at hu
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Trim.partial (hl : Trim x N L) (hi : i ≤ L) :
    ∑ k ∈ range (i+1), step x L k ≤ step x L 0 + 2 * step x L i := by
  induction i with
  | zero => simp; linarith [hl.minimum 0]
  | succ i ih =>
    rw [sum_range_succ]
    by_cases hz : i = 0
    · subst i
      simp
      linarith [hl.minimum 1]
    linarith [ih (by omega),hl.ratio (by omega : i < L) (Nat.pos_of_ne_zero hz)]

theorem Trim.series (hl : Trim x N L) :
    ∑ k ∈ range (L+1), step x L k ≤ 6 * Real.log x := by
  linarith [hl.partial le_rfl,hl.bound (Nat.zero_le _),hl.bound le_rfl]

theorem Trim.length (hl : Trim x N L) : (L:ℝ)+1 ≤ 8 * Real.log x := by
  linarith [hl.linear le_rfl,hl.bound le_rfl]

theorem Trim.indices (hl : Trim x N L) :
    ∑ k ∈ range (L+1), ((k:ℝ)+1) ≤ 64 * (Real.log x)^2 := by
  have hh : ∀ k ∈ range (L+1), (k:ℝ)+1 ≤ (L:ℝ)+1 :=
    fun k hk => add_le_add (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hk))) le_rfl
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,← sq]
  refine (pow_le_pow_left₀ (by positivity) hl.length 2).trans_eq ?_
  ring

#print axioms Trim.series
#print axioms Trim.indices

end Gate
end Dark
end QuantumLearning.Stationary
