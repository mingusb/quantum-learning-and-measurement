import LearnBridgeDarkRaw

/-!
# A normalization that dominates the total two-sided power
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

variable {U V W : Feature ι}

def radius (U : Feature ι) := traceFactor ι * ‖U‖

def near (U V : Feature ι) := radius (U-V)

theorem radius_pos (U : Feature ι) : 0 ≤ radius U := by
  unfold radius traceFactor
  positivity

theorem near_pos (U V : Feature ι) : 0 ≤ near U V := radius_pos _

theorem near_self (U : Feature ι) : near U U = 0 := by simp [near,radius]

theorem near_symm (U V : Feature ι) : near U V = near V U := by rw [near,near,radius,radius,norm_sub_rev]

theorem radius_add (U V : Feature ι) : radius (U+V) ≤ radius U + radius V := by
  rw [radius,radius,radius,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by unfold traceFactor; positivity)

theorem near_trans (U V W : Feature ι) : near U W ≤ near U V + near V W := by
  simpa [near] using radius_add (U-V) (V-W)

theorem target_zero (P : Spectrum ι M) (n : ℤ) :
    near (target P n) 0 ≤ traceFactor ι * P.both n := by
  rw [near,sub_zero,radius]
  exact mul_le_mul_of_nonneg_left (target_bound P n) (by unfold traceFactor; positivity)

theorem baseline_power (P : Spectrum ι M) (n : ℤ) (hb : radius U ≤ h) :
    P.both n ≤ h + near (target P n) U := by
  have h₀ := radius_add U (target P n - U)
  rw [add_sub_cancel] at h₀
  exact (trace_bound P n).trans (h₀.trans (add_le_add_left hb _))

variable [Nonempty ι]

theorem traceFactor_one (ι : Type) [Fintype ι] [Nonempty ι] : 1 ≤ traceFactor ι := by
  have hh := Fintype.card_pos (α := ι)
  have h : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast hh
  unfold traceFactor
  linarith

theorem traceFactor_pos (ι : Type) [Fintype ι] [Nonempty ι] : 0 < traceFactor ι :=
  zero_lt_one.trans_le (traceFactor_one ι)

theorem norm_le_radius (U : Feature ι) : ‖U‖ ≤ radius U :=
  le_mul_of_one_le_left (norm_nonneg _) (traceFactor_one ι)

def factor (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  traceFactor ι ^ j * rawFactor T ι j

theorem factor_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) :
    0 < factor T ι j := mul_pos (pow_pos (traceFactor_pos ι) _) (rawFactor_pos _ _ _)

theorem moments (T : Tuning M G) (j : ℕ) (hk : 0 < k) (ht : 0 < t)
    (h₀ : 1 ≤ k*B.κ*t) (h₁ : B.ρ+P.both n ≤ k*B.κ*t^2) :
    (observe B T P n k).avg (fun y => near (recover B T y) (target P n)^j) ≤
      factor T ι j * t^j := by
  simp only [near,radius,mul_pow,Law.left,factor,mul_assoc]
  exact mul_le_mul_of_nonneg_left (raw_moment T j hk ht h₀ h₁)
    (pow_nonneg (traceFactor_pos _).le _)

#print axioms baseline_power
#print axioms moments

end Dark
end QuantumLearning.Stationary
