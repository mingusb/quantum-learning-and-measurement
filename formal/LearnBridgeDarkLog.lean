import LearnBridgeDarkZoom

/-!
# Absorbing the logarithmic preparation load into a small positive power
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

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

def absorption (a : ℝ) := 16 * (1+2/a)^2 * (2:ℝ)^a

theorem absorption_pos (ha : 0 < a) : 0 < absorption a := by unfold absorption; positivity

theorem ceiling_power (hx : 1 ≤ x) (ha : 0 < a) :
    ceiling x ≤ 4 * ((1+2/a) * x^(a/2)) := by
  have hx' := zero_lt_one.trans_le hx
  have he := Real.one_le_rpow hx (by positivity : 0 ≤ a/2)
  rw [ceiling,Info.depth,Info.depth]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
  · exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) he
  have hh := Real.log_le_self (Real.rpow_nonneg hx'.le (a/2))
  rw [Real.log_rpow hx'] at hh
  field_simp
  linarith [mul_pos ha (Real.rpow_pos_of_pos hx' (a/2))]

theorem load_power (J : ℕ) (ha : 0 < a) :
    ceiling (2 * size J)^2 ≤ absorption a * dyad J a := by
  have hx := size_pos J
  have hh : 1 ≤ 2 * size J := by linarith [size_one J]
  refine (pow_le_pow_left₀ (ceiling_pos _).le (ceiling_power hh ha) 2).trans_eq ?_
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity)]
  rw [show a/2*(↑(2:ℕ):ℝ)=a by push_cast; ring,Real.mul_rpow (by norm_num) hx.le]
  unfold absorption dyad
  ring

def tiltPower (s : ℝ) := 1 / (4*(1+s+1/4))

theorem tiltPower_pos (hs : 0 < s) : 0 < tiltPower s := by unfold tiltPower; positivity

theorem tiltPower_le (hs : 0 < s) : tiltPower s ≤ 1 := by
  unfold tiltPower
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem tiltPower_eq (hs : 0 < s) :
    tiltPower s + (s+1/4) * tiltPower s = 1/4 := by
  unfold tiltPower
  field_simp
  ring

theorem tilted_min {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (ha : 0 < a) (ha' : a ≤ 1) :
    min U V ≤ U^(1-a) * V^a := by
  rcases le_total U V with h | h
  · rw [min_eq_left h]
    refine le_trans (b := U^(1-a) * U^a) ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hU.le h ha.le) (by positivity))
    rw [← Real.rpow_add hU,sub_add_cancel,Real.rpow_one]
  rw [min_eq_right h]
  refine le_trans (b := V^(1-a) * V^a) ?_ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hV.le h (by linarith)) (by positivity))
  rw [← Real.rpow_add hV,sub_add_cancel,Real.rpow_one]

#print axioms load_power
#print axioms tilted_min

end Dark
end QuantumLearning.Stationary
