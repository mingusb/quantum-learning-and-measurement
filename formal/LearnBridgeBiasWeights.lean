import LearnBridgeBiasComplex

/-!
# Common variance and small-signal weights for the two parities
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Original
open ProductTest Samples Wick.Readout
open Wick.Inverse (mix_ofReal mix_sub mix_add mix_left mix_right mix_div mix_const)
open scoped Classical
variable {X : Type} [Fintype X] {L : Law X} {k j : ℕ}
    {z : Set.Icc (0:ℝ) 1} {B : BinaryDevice} {ι : Type} [Fintype ι]
    {M G t u v w A R : ℝ} {T : Tuning M G} {P : Spectrum ι M} {n : ℤ}

def gain (T : Tuning M G) := 16 * level T

def cost (T : Tuning M G) := 1 + 2*|M| + level T

theorem gain_one (T : Tuning M G) : 1 ≤ gain T := by
  unfold gain
  linarith [level_one T]

theorem cost_one (T : Tuning M G) : 1 ≤ cost T := by
  unfold cost
  linarith [level_one T,abs_nonneg M]

theorem weight_power (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) :
    B.ρ + P.both n ≤ cost T * (B.ρ + 1) := by
  rw [mul_add,mul_one]
  exact add_le_add (le_mul_of_one_le_left B.rho_nonneg (cost_one T))
    ((P.both_bound n).trans (by unfold cost; linarith [le_abs_self M,level_pos T]))

theorem weight_odd (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (e : Bool) (a b : Channel ι) :
    ‖T.parity P (signed n e) a b true‖ * (B.ρ+1) ≤ cost T*(B.ρ+P.both n) := by
  rw [mul_add,mul_add,mul_one]
  have ho := T.parity_rare P (signed n e) a b
  refine add_le_add (mul_le_mul_of_nonneg_right
    ((ho.trans (T.band_le _ _)).trans (cost_one T)) B.rho_nonneg) (ho.trans ?_)
  rw [Tuning.band,both_signed]
  exact mul_le_mul_of_nonneg_right (by unfold cost level; linarith [abs_nonneg M]) (P.both_nonneg n)

theorem even_second (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (hk : 0 < k) (e : Bool) (a b : Channel ι) :
    (observe B T P n k).avg
      (fun y => ‖contrast B e a b false y - T.parity P (signed n e) a b false‖^2) ≤
      gain T*(B.ρ+1)/(k*B.κ) := by
  have := B.contrast
  refine (contrast_second B T P n hk e a b false (v := B.ρ+1)
    (fun i => add_le_add le_rfl (ideal _ _ _ _).property.2)).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num) (level_one T)) (add_nonneg B.rho_nonneg zero_le_one))
    (by positivity)

theorem odd_second (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (hk : 0 < k) (e : Bool) (a b : Channel ι) :
    (observe B T P n k).avg
      (fun y => ‖contrast B e a b true y - T.parity P (signed n e) a b true‖^2) ≤
      gain T*(B.ρ+P.both n)/(k*B.κ) := by
  rw [gain,mul_assoc]
  refine contrast_second B T P n hk e a b true ?_
  intro i
  have h := (proxy B T P n (e,a,b,true,i)).variance
  simpa only [weightAt,↓reduceIte,one_pow,one_mul] using h

#print axioms even_second
#print axioms odd_second

end Original
end Dark
end QuantumLearning.Stationary
