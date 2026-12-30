import LearnBridgeDarkMenu

/-!
# Stability of the parity ratio and two signed mode reports under channel noise
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

variable {y : Data ι k}

def parityFactor (T : Tuning M G) := 256 / T.amp^2

theorem parityFactor_pos (T : Tuning M G) : 0 < parityFactor T := by
  have := T.positive
  unfold parityFactor
  positivity

theorem parity_diff (h : ∀ z, discrepancy B T P n y z ≤ d)
    (e : Bool) (a b : Channel ι) (o : Bool) :
    (if o then 1 else T.band P n) *
    ‖Tuning.parityValue (fun z => reading B (y (e,z))) a b o -
       T.parity P (signed n e) a b o‖ ≤ 4*d := by
  rw [← T.parity_exact,Tuning.parityValue,Tuning.parityValue,read_sub]
  have hw : 0 ≤ if o then 1 else T.band P n := by split; exact zero_le_one; exact T.band_nonneg P n
  refine (mul_le_mul_of_nonneg_left (read_bound _) hw).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => d) (fun z _ => h (e,a,b,o,z))).trans_eq ?_
  simp [Spoke]

theorem pair_diff (h : ∀ z, discrepancy B T P n y z ≤ d)
    (e : Bool) (a b : Channel ι) :
    ‖T.estimatePair (fun z => reading B (y (e,z))) a b - P.mixed (signed n e) a b‖ ≤
      (64/T.amp^2)*d := by
  have ho := parity_diff h e a b true
  simp only [↓reduceIte,one_mul] at ho
  have he := parity_diff h e a b false
  simp only [Bool.false_eq_true,↓reduceIte] at he
  have hh := T.parity_rare P (signed n e) a b
  rw [Tuning.band,both_signed] at hh
  refine (T.pair_error P (signed n e) a b _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add ho ((mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans he))
    (by positivity : (0:ℝ) ≤ 8/T.amp^2)).trans_eq ?_
  ring

theorem recovery (hd : 0 ≤ d) (h : ∀ z, discrepancy B T P n y z ≤ d) :
    ‖recover B T y - target P n‖ ≤ parityFactor T * d := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (parityFactor_pos T).le hd)).mpr ?_
  rintro ⟨e,i,j⟩
  simp only [Pi.sub_apply,recover,target,Tuning.estimate,P.mode_parts,Spectrum.combine_sub]
  refine (Spectrum.combine_bound _).trans ((sum_le_sum fun a _ =>
    sum_le_sum fun b _ => pair_diff h e (i,a) (j,b)).trans_eq ?_)
  simp only [Fintype.sum_bool,parityFactor]
  ring

#print axioms recovery

end Dark
end QuantumLearning.Stationary
