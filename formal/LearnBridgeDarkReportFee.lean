import LearnBridgeDarkPremium

/-!
# A common charge for predetermined and adaptively chosen reporting counts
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

def reportFee (B : BinaryDevice) (P : Spectrum ι M) (s δ : ℝ) (K J r : ℕ) (n : ℤ) :=
  let ℓ := Bands.level n
  let t := resolution s δ K J ℓ
  startup B t (2*size J) r + (haze M ℓ + P.both n)/t^2 + extra s δ r ℓ

def subtotal (ι : Type) [Fintype ι] (M s : ℝ) :=
  (32 + 2 * scanFactor ι M s + 64*M) * shareSum s + 4 * premium s

theorem shareSum_pos (hs : 0 < s) : 0 < shareSum s := by
  have := order_pos hs
  exact add_pos (add_pos (geom_pos (by norm_num)) (geom_pos (by positivity))) (geom_pos zero_lt_one)

theorem subtotal_pos (ι : Type) [Fintype ι] (hm : 0 ≤ M) (hs : 0 < s) :
    0 < subtotal ι M s := by
  have := scanFactor_pos ι hm hs
  have := shareSum_pos hs
  have := premium_pos s
  unfold subtotal
  positivity

theorem reportFee_pos (B : BinaryDevice) (P : Spectrum ι M) (s : ℝ) (hδ : 0 < δ)
    (K J r : ℕ) (n : ℤ) : 0 < reportFee B P s δ K J r n := by
  have hs := startup_pos B (resolution_pos s hδ K J (Bands.level n)) (search_size J).le r
  have hq := P.both_nonneg n
  have hh := haze_nonneg P.nonneg (Bands.level n)
  have he := extra_nonneg s δ r (Bands.level n)
  unfold reportFee
  dsimp only
  positivity

theorem report_band (B : BinaryDevice) (r : ℕ) (hp : Moment P s) (hd : Layout s δ K J)
    (hl : ℓ ≤ J) :
    ∑ n ∈ shell ℓ, reportFee B P s δ K J r n ≤
      (32 + 2 * scanFactor ι M s + 64*M) * tariff B s δ K J r ℓ +
        4 * (size ℓ * extra s δ r ℓ) := by
  let t := resolution s δ K J ℓ
  have hh (n : ℤ) (hn : n ∈ shell ℓ) : reportFee B P s δ K J r n =
      startup B t (2*size J) r + (haze M ℓ + P.both n)/t^2 + extra s δ r ℓ := by
    simp [reportFee,shell_level hn,t]
  rw [sum_congr rfl hh,sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_comm _ (startup _ _ _ _),add_mul,← mul_assoc 4]
  exact add_le_add (add_le_add (resolution_start B r hp hd hl) (band_variance B r hp hd ℓ))
    (mul_le_mul_of_nonneg_right (shell_card ℓ) (extra_nonneg _ _ _ _))

theorem report_total (B : BinaryDevice) (r : ℕ) (hp : Moment P s) (hd : Layout s δ K J) :
    ∑ n ∈ frame J, reportFee B P s δ K J r n ≤ subtotal ι M s * gross B s δ J r := by
  have hδ := hd.frame.accuracy
  have hs := hd.frame.positive
  rw [frame_sum]
  refine (sum_le_sum fun ℓ hl => report_band B r hp hd
    (Nat.le_of_lt_succ (mem_range.mp hl))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hm := P.nonneg
  have hc := scanFactor_pos ι hm hs
  have ht := (tariff_sum B hs hδ K J r).trans (mul_le_mul_of_nonneg_right
    (gross_ge B s δ J r) (shareSum_pos hs).le)
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity :
      0 ≤ 32 + 2*scanFactor ι M s + 64*M))
    (mul_le_mul_of_nonneg_left (extra_price B r hd.frame) (by norm_num : (0:ℝ) ≤ 4))).trans_eq ?_
  unfold subtotal
  ring

#print axioms report_total

end Dark
end QuantumLearning.Stationary
