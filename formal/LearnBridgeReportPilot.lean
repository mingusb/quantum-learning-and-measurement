import LearnBridgeProjTotal
import LearnBridgeDarkAdaptive

/-!
# Exact pilot and response sizes in effective preparation units
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Reporting
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}

def initial (t : ℝ) := (⌈1/t⌉₊ : ℝ)
def initialShots (B : BinaryDevice) (t : ℝ) := Original.repetitions B (initial t)

theorem initial_bound (t : ℝ) : 1/t ≤ initial t := Nat.le_ceil _

theorem initial_ge (ht : 0 < t) (ht' : t ≤ 1) : 1 ≤ initial t :=
  ((one_le_div ht).mpr ht').trans (initial_bound t)

theorem initial_le (ht : 0 < t) (ht' : t ≤ 1) : initial t ≤ 2/t := by
  have hu : initial t < 1/t+1 := Nat.ceil_lt_add_one (by positivity)
  rw [show 2/t = 1/t + 1/t by ring]
  linarith [(one_le_div ht).mpr ht']

theorem pilot_adequate (B : BinaryDevice) (ht : 0 < t) :
    1 ≤ initialShots B t * B.κ * t :=
  (div_le_iff₀ ht).mp ((initial_bound t).trans (Original.effective B _))

def response (t : ℝ) (w : Outcomes k) := initial t * (1+count w)
def responseShots (B : BinaryDevice) (t : ℝ) (w : Outcomes k) :=
  Original.repetitions B (response t w)

theorem response_ge (ht : 0 < t) (w : Outcomes k) :
    1/t ≤ response t w := by
  have he := initial_bound t
  have hp := (by positivity : 0 < 1/t).trans_le he
  exact he.trans (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right (count_nonneg _)))

theorem response_pos (ht : 0 < t) (w : Outcomes k) :
    0 < response t w := lt_of_lt_of_le (by positivity) (response_ge ht _)

theorem response_inverse (ht : 0 < t) (w : Outcomes k) :
    1/response t w ≤ t :=
  (div_le_iff₀ (response_pos ht w)).mpr ((div_le_iff₀' ht).mp (response_ge ht _))

theorem count_le (ht : 0 < t) (w : Outcomes k) :
    count w ≤ t * response t w := by
  have h := (div_le_iff₀' ht).mp (initial_bound t)
  rw [response,← mul_assoc]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (add_nonneg zero_le_one (count_nonneg w)) h)

abbrev Record (B : BinaryDevice) (ι : Type) (t : ℝ) :=
  Σ w : Outcomes (initialShots B t), Data ι (responseShots B t w)

variable [Nonempty ι]

def twoBatch (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (t : ℝ) : Law (Record B ι t) :=
  joint (iid (coin (pilot B T P n)) (initialShots B t))
    fun w => observe B T P n (responseShots B t w)

def estimate (T : Tuning M G) (r : Record B ι t) := Original.read B T r.2

#print axioms pilot_adequate
#print axioms response_inverse
#print axioms count_le

end Reporting
end Dark
end QuantumLearning.Stationary
